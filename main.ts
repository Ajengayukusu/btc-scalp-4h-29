// btc-scalp-4h-29: a scalping bot for the make.fun BTC scalp race.
// Trades Coinbase Wrapped BTC (CBBTC) against USDC on 1-minute bars under
// protocol agent-fun/bars-replay/v1 (newline-delimited JSON on stdin/stdout).
//
// Strategy (three layers, one position, long only):
//  1. Swing core: when the 30-bar return falls to -60 bps or worse the market
//     has over-dropped, so buy 80% of cash; sell everything when the 30-bar
//     return reaches +80 bps, or when the position is 120 bps under its entry.
//  2. Jump bounce: after a single bar drops 12 bps or more the pool price has
//     usually overshot, so buy $150 and sell it when it recovers 15 bps, falls
//     a further 15 bps, or after 10 bars.
//  3. Tactical churn: small $110 round trips, one per 12 bars, until 22 filled
//     orders are reached, so the bot trades often enough to meet the race's
//     20-trade bar. The churn stops once the count is met.
//
// Every order fills at the next bar's open, so every signal is judged on closes
// the bot has already seen. All decisions are deterministic functions of the
// bars, fills and account the harness sends: no clock, no randomness, no
// network, no files. Amounts are integers throughout (micro-USDC and 1e-8 BTC).

import { createInterface } from 'node:readline';

// ---------------------------------------------------------------- constants

const SYMBOL = 'CBBTC';
const MAX_SLIPPAGE_BPS = 300;
let minNotional = 100_000_000n; // 100 USDC fallback, in micro-USDC; replaced
// from hello.fees.min_notional_quote_units when the harness sends it.
const BPS = 10_000n;

// Swing core.
const CORE_LOOKBACK = 30; // bars
const CORE_ENTER_BPS = -60n; // 30-bar return at or below this buys
const CORE_EXIT_BPS = 80n; // 30-bar return at or above this sells
const CORE_STOP_BPS = -120n; // position return at or below this sells
const CORE_FRACTION_NUM = 80n; // buy 80% of cash
const CORE_FRACTION_DEN = 100n;

// Jump bounce.
const BOUNCE_DROP_BPS = -12n; // 1-bar return at or below this buys
const BOUNCE_SIZE = 150_000_000n; // 150 USDC
const BOUNCE_TARGET_BPS = 15n;
const BOUNCE_STOP_BPS = -15n;
const BOUNCE_MAX_HOLD = 10; // bars

// Tactical churn.
const CHURN_EVERY = 12; // bars between churn round trips
const CHURN_SIZE = 110_000_000n; // 110 USDC (buffer over the $100 minimum)
const CHURN_TARGET = 22; // stop churning once this many orders have filled

// ---------------------------------------------------------------- wire types

interface Bar {
  symbol: string;
  t: number;
  o: string;
  h: string;
  l: string;
  c: string;
  v: string | null;
  o_depth: string[];
  c_depth: string[];
}

interface Fill {
  client_id: string;
  symbol: string;
  side: 'buy' | 'sell';
  status: 'filled' | 'rejected';
  reason: string | null;
  decided_bar: number;
  fill_bar: number;
  price: string;
  qty: string;
  notional_quote_units: string;
  fee_quote_units: string;
}

interface Position {
  symbol: string;
  qty: string;
  cost_quote_units: string;
}

interface Account {
  cash_quote_units: string;
  positions: Position[];
  equity_quote_units: string;
}

interface Hello {
  type: 'hello';
  protocol: string;
  seed: string;
  symbols: { symbol: string; mint: string; price_scale: number; qty_scale: number }[];
  capital: { quote: string; quote_scale: number; quote_units: string };
  bar_interval: string;
  first_close_ms: number;
  caps: {
    max_open_positions: number;
    max_orders_per_bar: number;
    max_weight_bps: number;
    shorts: boolean;
    leverage: boolean;
  };
  fees: { fee_bps: number; slippage_bps: number; min_notional_quote_units: string };
  latency_bars: number;
  warmup_bars?: number;
}

interface Batch {
  type: 'batch';
  seq: number;
  t: number;
  bars: Bar[];
  fills: Fill[];
  account: Account;
}

interface Done {
  type: 'done';
  seq: number;
  reason: string;
  account: Account;
}

type Order =
  | {
      side: 'buy';
      client_id: string;
      symbol: string;
      notional_quote_units: string;
      max_slippage_bps: number;
    }
  | {
      side: 'sell';
      client_id: string;
      symbol: string;
      qty: string;
      max_slippage_bps: number;
    };

// ---------------------------------------------------------------- state

let priceScale = 5;
let qtyScale = 8;
let quoteScale = 6;
let warmupBars = 0;
let started = false;

const closes: bigint[] = []; // CBBTC closes, in arrival order
let cash = 0n;
let qty = 0n; // CBBTC held, in 1e-8 units
let filledCount = 0;

let orderNo = 0;
function nextId(): string {
  orderNo += 1;
  return `o${orderNo}`;
}

// Swing core state.
let coreActive = false;
let coreEntry = 0n;
let coreCid: string | null = null;

// Jump bounce state.
let bounceQty = 0n;
let bounceEntry = 0n;
let bounceBar = 0;
let bounceCid: string | null = null;

// Tactical churn state: 'idle' | 'buying' (buy decided, fill pending) |
// 'bought' (buy filled, sell still to do).
let churn: 'idle' | 'buying' | 'bought' = 'idle';
let churnQty = 0n;
let churnCid: string | null = null;
let churnLastBar = -1_000_000_000;

// ---------------------------------------------------------------- helpers

// What `q` units of the symbol are worth at `price`, in micro-USDC.
function valueOf(q: bigint, price: bigint): bigint {
  return (q * price * 10n ** BigInt(quoteScale)) / 10n ** BigInt(qtyScale + priceScale);
}

// Asset units needed to spend `notional` micro-USDC at `price`, rounded up so
// a later sale of that quantity is worth at least `notional`.
function qtyFor(notional: bigint, price: bigint): bigint {
  const num = notional * 10n ** BigInt(qtyScale + priceScale);
  const den = price * 10n ** BigInt(quoteScale);
  return (num + den - 1n) / den;
}

// Return of the latest close against the close `back` bars ago, in bps.
function returnBps(back: number): bigint | null {
  if (closes.length <= back) return null;
  const now = closes[closes.length - 1];
  const then = closes[closes.length - 1 - back];
  if (then === 0n) return null;
  return (now * BPS) / then - BPS;
}

function buy(notional: bigint): Order {
  return {
    side: 'buy',
    client_id: nextId(),
    symbol: SYMBOL,
    notional_quote_units: notional.toString(),
    max_slippage_bps: MAX_SLIPPAGE_BPS,
  };
}

function sell(q: bigint): Order {
  return {
    side: 'sell',
    client_id: nextId(),
    symbol: SYMBOL,
    qty: q.toString(),
    max_slippage_bps: MAX_SLIPPAGE_BPS,
  };
}

// ---------------------------------------------------------------- decision

function decide(seq: number): Order[] {
  const close = closes[closes.length - 1];

  // 1. Churn leg two: sell the quantity the churn buy filled.
  if (churn === 'bought') {
    let q = churnQty < qty ? churnQty : qty;
    if (q <= 0n) {
      churn = 'idle';
      churnQty = 0n;
    } else {
      // Do not strand dust below the minimum notional: sell it all instead.
      if (qty - q > 0n && valueOf(qty - q, close) < minNotional) q = qty;
      churn = 'idle';
      churnQty = 0n;
      return [sell(q)];
    }
  }

  // 2. Swing core exit: sell everything.
  if (coreActive && qty > 0n) {
    const r30 = returnBps(CORE_LOOKBACK);
    const ret = (close * BPS) / coreEntry - BPS;
    if ((r30 !== null && r30 >= CORE_EXIT_BPS) || ret <= CORE_STOP_BPS) {
      coreActive = false;
      bounceQty = 0n;
      bounceCid = null;
      churn = 'idle';
      churnQty = 0n;
      churnCid = null;
      return [sell(qty)];
    }
  }
  if (coreActive && qty === 0n) coreActive = false;

  // 3. Jump bounce exit: sell just the bounce quantity.
  if (bounceQty > 0n && qty > 0n) {
    const ret = (close * BPS) / bounceEntry - BPS;
    if (ret >= BOUNCE_TARGET_BPS || ret <= BOUNCE_STOP_BPS || seq - bounceBar >= BOUNCE_MAX_HOLD) {
      let q = bounceQty < qty ? bounceQty : qty;
      if (qty - q > 0n && valueOf(qty - q, close) < minNotional) q = qty;
      bounceQty = 0n;
      if (q > 0n) return [sell(q)];
      return [];
    }
    return []; // bounce open: hold, no new entries this bar.
  }
  if (bounceQty > 0n && qty === 0n) bounceQty = 0n;

  // 4. Stray position safety: flat by every signal but still holding.
  if (qty > 0n && !coreActive && bounceQty === 0n && churn === 'idle') {
    return [sell(qty)];
  }

  // 5. Swing core entry.
  if (!coreActive && closes.length > CORE_LOOKBACK) {
    const r30 = returnBps(CORE_LOOKBACK);
    if (r30 !== null && r30 <= CORE_ENTER_BPS) {
      let notional = (cash * CORE_FRACTION_NUM) / CORE_FRACTION_DEN;
      if (notional < minNotional) notional = minNotional;
      if (notional > cash) notional = cash;
      if (notional >= minNotional) {
        coreActive = true;
        coreEntry = close;
        const o = buy(notional);
        coreCid = o.client_id;
        return [o];
      }
    }
  }

  // 6. Jump bounce entry.
  if (!coreActive && closes.length >= 2 && cash >= BOUNCE_SIZE) {
    const r1 = returnBps(1);
    if (r1 !== null && r1 <= BOUNCE_DROP_BPS) {
      bounceEntry = close;
      bounceBar = seq;
      bounceQty = qtyFor(BOUNCE_SIZE, close);
      const o = buy(BOUNCE_SIZE);
      bounceCid = o.client_id;
      return [o];
    }
  }

  // 7. Tactical churn leg one: buy $110, only until the fill target is met.
  if (filledCount < CHURN_TARGET && seq - churnLastBar >= CHURN_EVERY && churn === 'idle') {
    if (cash >= CHURN_SIZE) {
      churnLastBar = seq;
      churn = 'buying';
      const o = buy(CHURN_SIZE);
      churnCid = o.client_id;
      return [o];
    }
  }

  return [];
}

// ---------------------------------------------------------------- wire loop

async function main(): Promise<void> {
  const lines = createInterface({ input: process.stdin, crlfDelay: Infinity });
  for await (const line of lines) {
    if (line.trim() === '') continue;
    const msg = JSON.parse(line) as Hello | Batch | Done;
    if (msg.type === 'hello') {
      const h = msg as Hello;
      if (h.protocol !== 'agent-fun/bars-replay/v1') throw new Error(`unsupported protocol ${h.protocol}`);
      const sym = h.symbols.find((s) => s.symbol === SYMBOL);
      if (sym === undefined) throw new Error(`symbol ${SYMBOL} not in hello`);
      priceScale = sym.price_scale;
      qtyScale = sym.qty_scale;
      quoteScale = h.capital.quote_scale;
      if (h.fees !== undefined && h.fees.min_notional_quote_units !== undefined) {
        minNotional = BigInt(h.fees.min_notional_quote_units);
      }
      warmupBars = h.warmup_bars ?? 0;
      cash = BigInt(h.capital.quote_units);
      started = true;
    } else if (msg.type === 'batch') {
      if (!started) throw new Error('batch before hello');
      const b = msg as Batch;
      // Fold the account in first: it already reflects this batch's fills.
      cash = BigInt(b.account.cash_quote_units);
      qty = 0n;
      for (const p of b.account.positions) {
        if (p.symbol === SYMBOL) qty = BigInt(p.qty);
      }
      // Reconcile tracked quantities against the fills this batch reports.
      for (const f of b.fills) {
        if (f.status === 'filled') {
          filledCount += 1;
          if (f.side === 'buy' && bounceCid !== null && f.client_id === bounceCid) {
            bounceQty = BigInt(f.qty);
            bounceCid = null;
          } else if (f.side === 'buy' && churnCid !== null && f.client_id === churnCid) {
            churnQty = BigInt(f.qty);
            churn = 'bought';
            churnCid = null;
          } else if (f.side === 'buy' && coreCid !== null && f.client_id === coreCid) {
            coreCid = null;
          }
        } else if (f.status === 'rejected') {
          if (churnCid !== null && f.client_id === churnCid) {
            churn = 'idle';
            churnQty = 0n;
            churnCid = null;
          }
          if (bounceCid !== null && f.client_id === bounceCid) {
            bounceQty = 0n;
            bounceCid = null;
          }
          if (coreCid !== null && f.client_id === coreCid) {
            coreActive = false;
            coreCid = null;
          }
        }
      }
      // Record this bar's close, if the symbol is present. Warm-up bars count
      // toward history too; only the orders are held back until the scored
      // window starts.
      const bar = b.bars.find((x) => x.symbol === SYMBOL);
      let orders: Order[] = [];
      if (bar !== undefined) {
        closes.push(BigInt(bar.c));
        if (b.seq >= warmupBars) orders = decide(b.seq);
      }
      process.stdout.write(`${JSON.stringify({ type: 'reply', seq: b.seq, orders })}\n`);
    } else if (msg.type === 'done') {
      return;
    } else {
      throw new Error(`unknown message type ${(msg as { type?: unknown }).type}`);
    }
  }
}

main().catch((err: unknown) => {
  console.error(err instanceof Error ? err.stack ?? err.message : String(err));
  process.exit(1);
});
