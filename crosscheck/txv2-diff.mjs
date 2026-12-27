// txv2-diff: differential runner over txv2-lean conformance vectors.
// Implementations:
//   lean   : txv2-lean model result stored in vectors/conformance.json
//   agave  : agave-transaction-view 10.1.0 @ c166a83a (crosscheck/target/debug/txv2-crosscheck)
//   kit    : @solana/kit 8.7.0-experimental-20261222145545 getTransactionDecoder
//   web3   : @solana/web3.js 4.0.0-experimental-20261223183733
//            v1 -> VersionedTransaction.deserialize, v2 -> TransactionV2.from (sizeLimit 8192 and 12288)
//   fd     : Firedancer fd_txn_parse from PR #13202 head d6512209 (crosscheck/firedancer/fd_harness)
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';

const root = path.resolve(path.dirname(new URL(import.meta.url).pathname), '..');
// Preview JS SDKs: `npm install` in crosscheck/ installs the pinned @solana/web3.js,
// which bundles the pinned @solana/kit. TXV2_SDK_ROOT may point at another node_modules/@solana.
const sdkRoot = process.env.TXV2_SDK_ROOT ?? path.resolve(path.dirname(new URL(import.meta.url).pathname), 'node_modules/@solana');
const kit = await import(sdkRoot + '/web3.js/node_modules/@solana/kit/dist/index.node.mjs');
const w3 = await import(sdkRoot + '/web3.js/lib/index.esm.js');
const kitVersion = JSON.parse(fs.readFileSync(sdkRoot + '/web3.js/node_modules/@solana/kit/package.json', 'utf8')).version;
const w3Version = JSON.parse(fs.readFileSync(sdkRoot + '/web3.js/package.json', 'utf8')).version;

const doc = JSON.parse(fs.readFileSync(root + '/vectors/conformance.json', 'utf8'));
const txVectors = doc.vectors.filter(v => v.category !== 'compact-u16');

// Supplemental probes derived from the live Edgenet v2 fixture (real ML-DSA-44 key and bump).
const live = Buffer.from(txVectors.find(v => v.id === 'live-edgenet-slot-2118255-v2').hex, 'hex');
const liveMsgLen = 392;
const mut = f => { const b = Buffer.from(live); f(b); return b; };
const supplemental = [
  ['live-trailing-byte', 'live v2 fixture plus one trailing byte', Buffer.concat([live, Buffer.from([0])])],
  ['live-truncated-signature', 'live v2 fixture missing its last byte', live.subarray(0, live.length - 1)],
  ['live-unknown-scheme-0x02', 'live v2 fixture with typed signature scheme byte set to 0x02', mut(b => { b[liveMsgLen] = 2; })],
  ['live-relabelled-v1', 'live v2 fixture with version byte changed from 0x82 to 0x81', mut(b => { b[0] = 0x81; })],
].map(([id, description, b]) => ({ id, category: 'supplemental-live-mutation', description, byteLength: b.length, hex: b.toString('hex'), supplemental: true }));

const all = [...txVectors, ...supplemental];

// Agave: run the existing Rust cross-check on a doc containing all rows.
const agaveDoc = { vectors: all.map(v => ({ ...v, decoded: v.decoded ?? { parse: 'n/a', error: '', sanitize: '' } })) };
const agaveInput = root + '/crosscheck/diff-agave-input.json';
fs.writeFileSync(agaveInput, JSON.stringify(agaveDoc));
const agaveOut = execFileSync(root + '/crosscheck/target/debug/txv2-crosscheck', [agaveInput], { encoding: 'utf8' });
const agave = {};
for (const line of agaveOut.split('\n')) {
  const m = line.match(/^(agree|DISAGREE)\s+(\S+) bytes=(\d+) lean=.*?\| rust unsanitized=(\w+) sanitized=(\w+)(?: version=(\w+) sigs=(\d+) msg_len=(\d+))?/);
  if (m) agave[m[2]] = { unsanitized: m[4], sanitized: m[5], version: m[6] ?? null, sigs: m[7] ? +m[7] : null, msgLen: m[8] ? +m[8] : null };
}

// Firedancer
const tsv = root + '/crosscheck/firedancer/diff-input.tsv';
fs.writeFileSync(tsv, all.map(v => v.id + '\t' + v.hex).join('\n') + '\n');
const fdOut = execFileSync(root + '/crosscheck/firedancer/fd_harness', [tsv], { encoding: 'utf8' });
const fd = {};
for (const line of fdOut.split('\n')) {
  const p = line.split('\t');
  if (p.length < 3) continue;
  if (p[2] === 'ok') {
    const kv = Object.fromEntries(p.slice(3).map(x => x.split('=')));
    fd[p[0]] = { result: 'accept', version: +kv.version, sigs: +kv.sigs, msgLen: +kv.msg_sz };
  } else fd[p[0]] = { result: 'reject' };
}

const short = e => String(e?.message ?? e).replace(/\s+/g, ' ').slice(0, 140);
const rows = [];
for (const v of all) {
  const bytes = new Uint8Array(Buffer.from(v.hex, 'hex'));
  const first = bytes.length ? bytes[0] : null;
  const row = { id: v.id, category: v.category, bytes: v.byteLength, supplemental: !!v.supplemental };

  if (v.supplemental) row.lean = { result: 'not-run', note: 'supplemental probe; expected from spec' };
  else {
    const d = v.decoded;
    row.lean = {
      parse: d.parse, sanitize: d.sanitize ?? null, error: d.error ?? null,
      structural: d.parse === 'ok' && d.sanitize === 'ok' ? 'accept' : 'reject',
      version: d.versionByte === 129 ? 1 : d.versionByte === 130 ? 2 : null,
      sigs: d.numRequiredSignatures ?? null, msgLen: d.messageBytes ?? null,
      sizeInactive: v.model.simd0791Inactive, sizeActive: v.model.simd0791Active,
    };
  }

  const a = agave[v.id];
  row.agave = a ? { framing: a.unsanitized === 'ok' ? 'accept' : 'reject', sanitized: a.sanitized === 'ok' ? 'accept' : 'reject', version: a.version, sigs: a.sigs, msgLen: a.msgLen } : null;

  try {
    const tx = kit.getTransactionDecoder().decode(bytes);
    const mb = tx.messageBytes;
    const ver = mb[0] & 0x80 ? mb[0] & 0x7f : 'legacy';
    let consumed = null, msgErr = null;
    try { consumed = kit.getCompiledTransactionMessageDecoder().read(mb, 0)[1]; } catch (e) { msgErr = short(e); }
    const sigEntries = Object.values(tx.signatures);
    row.kit = { result: 'accept', version: ver, sigs: sigEntries.length, msgLen: mb.length, messageDecoderConsumed: consumed, messageFullyConsumed: consumed === mb.length, missingSigs: sigEntries.filter(s => s === null).length, msgErr };
  } catch (e) { row.kit = { result: 'reject', error: short(e) }; }

  // web3.js: route by first byte. v1 -> VersionedTransaction.deserialize, v2 -> TransactionV2.from.
  const w = { route: first === 0x81 ? 'VersionedTransaction.deserialize' : first === 0x82 ? 'TransactionV2.from' : 'VersionedTransaction.deserialize' };
  if (first === 0x82) {
    for (const lim of [8192, 12288]) {
      try {
        const t = await w3.TransactionV2.from(bytes, { sizeLimit: lim });
        let msgLen = null; try { msgLen = t.serializeMessage().length; } catch {}
        let sigs = null; try { sigs = t.signatures.length; } catch {}
        w['limit' + lim] = { result: 'accept', version: 2, sigs, msgLen };
      } catch (e) { w['limit' + lim] = { result: 'reject', error: short(e) }; }
    }
  } else {
    try {
      const t = w3.VersionedTransaction.deserialize(bytes);
      const same = Buffer.from(t.serialize()).equals(Buffer.from(bytes));
      w.result = { result: 'accept', version: t.message.version, sigs: t.signatures.length, reserializesSame: same };
    } catch (e) { w.result = { result: 'reject', error: short(e) }; }
    if (first === 0x82) {}
  }
  row.web3 = w;
  row.firedancer = fd[v.id] ?? null;
  rows.push(row);
}

fs.writeFileSync(root + '/crosscheck/diff-results.json', JSON.stringify({ kitVersion, w3Version, rows }, null, 2) + '\n');

// Human-readable log
const fmtLean = r => r.lean.result === 'not-run' ? 'not-run' : r.lean.structural + ' (parse ' + r.lean.parse + (r.lean.error ? ':' + r.lean.error : '') + ', sanitize ' + (r.lean.sanitize ?? '-') + '; size inactive ' + r.lean.sizeInactive + ', active ' + r.lean.sizeActive + ')' + (r.lean.parse === 'ok' ? ' v' + r.lean.version + ' sigs ' + r.lean.sigs + ' msg ' + r.lean.msgLen : '');
const fmtAgave = a => a ? 'framing ' + a.framing + ', sanitized ' + a.sanitized + (a.version ? ' ' + a.version + ' sigs ' + a.sigs + ' msg ' + a.msgLen : '') : 'n/a';
const fmtKit = k => k.result === 'accept' ? 'accept v' + k.version + ' sigs ' + k.sigs + ' msg ' + k.msgLen + (k.messageFullyConsumed ? '' : ' [message decoder consumed ' + k.messageDecoderConsumed + ' of ' + k.msgLen + ']') + (k.missingSigs ? ' [' + k.missingSigs + ' signature(s) read as missing: zero bytes]' : '') : 'reject: ' + k.error;
const fmtW = w => w.route === 'TransactionV2.from' ? '@8192 ' + (w.limit8192.result === 'accept' ? 'accept msg ' + w.limit8192.msgLen + ' sigs ' + w.limit8192.sigs : 'reject: ' + w.limit8192.error) + ' | @12288 ' + (w.limit12288.result === 'accept' ? 'accept msg ' + w.limit12288.msgLen + ' sigs ' + w.limit12288.sigs : 'reject: ' + w.limit12288.error) : (w.result.result === 'accept' ? 'accept v' + w.result.version + ' sigs ' + w.result.sigs + (w.result.reserializesSame ? ' reserializes-same' : ' reserializes-DIFFERENT') : 'reject: ' + w.result.error);
const fmtFd = f => f ? (f.result === 'accept' ? 'accept v' + f.version + ' sigs ' + f.sigs + ' msg ' + f.msgLen : 'reject') : 'n/a';
const lines = [];
lines.push('txv2-diff differential log');
lines.push('kit ' + kitVersion + ' | web3.js ' + w3Version + ' | agave-transaction-view 10.1.0 @ c166a83a | firedancer PR #13202 @ d6512209');
lines.push('rows: ' + txVectors.length + ' transaction vectors + ' + supplemental.length + ' supplemental live-fixture mutations');
lines.push('');
for (const r of rows) {
  lines.push('== ' + r.id + ' (' + r.bytes + ' B, ' + r.category + ')');
  lines.push('  lean      : ' + fmtLean(r));
  lines.push('  agave     : ' + fmtAgave(r.agave));
  lines.push('  kit       : ' + fmtKit(r.kit));
  lines.push('  web3.js   : ' + r.web3.route + ': ' + fmtW(r.web3));
  lines.push('  firedancer: ' + fmtFd(r.firedancer));
}
fs.writeFileSync(root + '/crosscheck/diff.log', lines.join('\n') + '\n');
console.log(lines.join('\n'));
