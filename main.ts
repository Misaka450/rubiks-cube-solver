import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';
const MOVE_FACE = new Uint8Array(18);
for (let m = 0; m < 18; m++) MOVE_FACE[m] = (m / 3) | 0;

// ---------------------------------------------------------------- Cubie model
const CC = ['0321', '3047', '0154', '4567', '1265', '2376'].map(s => [...s].map(c => parseInt(c, 16)));
const EC = ['0321', '084b', '1958', '4567', '2a69', '3b7a'].map(s => [...s].map(c => parseInt(c, 16)));
const CF = [8,9,20, 6,18,38, 0,36,47, 2,45,11, 29,26,15, 27,44,24, 33,53,42, 35,17,51];
const EF = [5,10, 7,19, 3,37, 1,46, 32,16, 28,25, 30,43, 34,52, 23,12, 21,41, 50,39, 48,14];

const idCube = () => ({
  cp: [0,1,2,3,4,5,6,7],
  co: [0,0,0,0,0,0,0,0],
  ep: [0,1,2,3,4,5,6,7,8,9,10,11],
  eo: [0,0,0,0,0,0,0,0,0,0,0,0],
});
const cloneCube = c => ({ cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() });

function turnFace(c, f) {
  const cc = CC[f], ec = EC[f];
  let a = c.cp[cc[0]], b = c.co[cc[0]], i = 0;
  for (; i < 3; i++) {
    c.cp[cc[i]] = c.cp[cc[i + 1]];
    c.co[cc[i]] = (c.co[cc[i + 1]] + (f % 3 ? (i & 1) + 1 : 0)) % 3;
  }
  c.cp[cc[3]] = a;
  c.co[cc[3]] = (b + (f % 3 ? 2 : 0)) % 3;
  a = c.ep[ec[0]];
  b = c.eo[ec[0]];
  const fl = f % 3 === 2 ? 1 : 0;
  for (i = 0; i < 3; i++) {
    c.ep[ec[i]] = c.ep[ec[i + 1]];
    c.eo[ec[i]] = c.eo[ec[i + 1]] ^ fl;
  }
  c.ep[ec[3]] = a;
  c.eo[ec[3]] = b ^ fl;
}

function applyMove(c, m) {
  const f = MOVE_FACE[m];
  for (let k = 0; k <= m % 3; k++) turnFace(c, f);
  return c;
}

function invertCube(c) {
  const r = idCube();
  for (let i = 0; i < 8; i++) { r.cp[c.cp[i]] = i; r.co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { r.ep[c.ep[i]] = i; r.eo[c.ep[i]] = c.eo[i]; }
  return r;
}

// ---------------------------------------------------------------- Independent 54-facelet verifier (Zero-trust safety lock)
const BASIC_REF = [
  { cp: [3,0,1,2,4,5,6,7], co: [0,0,0,0,0,0,0,0], ep: [3,0,1,2,4,5,6,7,8,9,10,11], eo: [0,0,0,0,0,0,0,0,0,0,0,0] },
  { cp: [4,1,2,0,7,5,6,3], co: [2,0,0,1,1,0,0,2], ep: [8,1,2,3,11,5,6,7,4,9,10,0], eo: [0,0,0,0,0,0,0,0,0,0,0,0] },
  { cp: [1,5,2,3,0,4,6,7], co: [1,2,0,0,2,1,0,0], ep: [0,9,2,3,4,8,6,7,1,5,10,11], eo: [0,1,0,0,0,1,0,0,1,1,0,0] },
  { cp: [0,1,2,3,5,6,7,4], co: [0,0,0,0,0,0,0,0], ep: [0,1,2,3,5,6,7,4,8,9,10,11], eo: [0,0,0,0,0,0,0,0,0,0,0,0] },
  { cp: [0,2,6,3,4,1,5,7], co: [0,1,2,0,0,2,1,0], ep: [0,1,10,3,4,5,9,7,8,2,6,11], eo: [0,0,0,0,0,0,0,0,0,0,0,0] },
  { cp: [0,1,3,7,4,5,2,6], co: [0,0,1,2,0,0,2,1], ep: [0,1,2,11,4,5,6,10,8,9,3,7], eo: [0,0,0,1,0,0,0,1,0,0,1,1] },
];

const FACELET_PERM = Array.from({ length: 6 }, (_, f) => {
  const perm = new Uint8Array(54);
  for (let i = 0; i < 54; i++) perm[i] = i;
  const m = BASIC_REF[f];
  for (let to = 0; to < 8; to++) {
    const from = m.cp[to], ori = m.co[to];
    for (let n = 0; n < 3; n++) perm[CF[to * 3 + ((n + ori) % 3)]] = CF[from * 3 + n];
  }
  for (let to = 0; to < 12; to++) {
    const from = m.ep[to], ori = m.eo[to];
    for (let n = 0; n < 2; n++) perm[EF[to * 2 + ((n + ori) & 1)]] = EF[from * 2 + n];
  }
  return perm;
});

const VERIFY_BUF_A = new Uint8Array(54);
const VERIFY_BUF_B = new Uint8Array(54);
function verifyOnFacelets(origFacelets, moves) {
  let a = VERIFY_BUF_A, b = VERIFY_BUF_B;
  for (let i = 0; i < 54; i++) a[i] = origFacelets.charCodeAt(i);
  for (let k = 0; k < moves.length; k++) {
    const m = moves[k];
    if (m < 0 || m >= 18) return false;
    const perm = FACELET_PERM[MOVE_FACE[m]];
    const reps = (m % 3) + 1;
    for (let r = 0; r < reps; r++) {
      for (let i = 0; i < 54; i++) b[i] = a[perm[i]];
      const t = a; a = b; b = t;
    }
  }
  for (let f = 0; f < 6; f++) {
    const code = FACES.charCodeAt(f);
    const base = f * 9;
    for (let i = 0; i < 9; i++) if (a[base + i] !== code) return false;
  }
  return true;
}

// ---------------------------------------------------------------- Canonical move merge
function canonicalMerge(seq) {
  let cur = seq.slice();
  for (;;) {
    const out = [];
    let i = 0;
    const n = cur.length;
    while (i < n) {
      const ax = MOVE_FACE[cur[i]] % 3;
      let p0 = 0, p1 = 0;
      while (i < n && (MOVE_FACE[cur[i]] % 3) === ax) {
        const m = cur[i++];
        const pow = (m % 3) + 1;
        if (MOVE_FACE[m] < 3) p0 = (p0 + pow) & 3;
        else p1 = (p1 + pow) & 3;
      }
      if (p0) out.push(ax * 3 + (p0 - 1));
      if (p1) out.push((ax + 3) * 3 + (p1 - 1));
    }
    if (out.length === cur.length) return out;
    cur = out;
  }
}

// ---------------------------------------------------------------- 3D Geometry: Axis Rotation & D4h Symmetries
const BASIS = [
  [[0,1,0], [1,0,0], [0,0,1]],   // U
  [[1,0,0], [0,0,-1], [0,-1,0]], // R
  [[0,0,1], [1,0,0], [0,-1,0]],  // F
  [[0,-1,0], [1,0,0], [0,0,-1]], // D
  [[-1,0,0], [0,0,1], [0,-1,0]], // L
  [[0,0,-1], [-1,0,0], [0,-1,0]],// B
];
const vecEq = (a, b) => a[0] === b[0] && a[1] === b[1] && a[2] === b[2];
const vecAdd = (a, b, s) => [a[0] + b[0] * s, a[1] + b[1] * s, a[2] + b[2] * s];
const POS3D = [];
for (let f = 0; f < 6; f++) {
  const [N, R, D] = BASIS[f];
  for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) {
    POS3D.push([vecAdd(vecAdd(N, R, c - 1), D, r - 1), N]);
  }
}

const FMAP = [1, 2, 0, 4, 5, 3];
const INV_FMAP = [2, 0, 1, 5, 3, 4];

const ROT_PERM = (() => {
  const perm = new Int8Array(54);
  for (let idx = 0; idx < 54; idx++) {
    const [p, N] = POS3D[idx];
    const rp = [p[1], p[2], p[0]], rN = [N[1], N[2], N[0]];
    const dst = POS3D.findIndex(([q, M]) => vecEq(q, rp) && vecEq(M, rN));
    perm[dst] = idx;
  }
  return perm;
})();

function rotFacelets(s) {
  const out = new Array(54);
  for (let i = 0; i < 54; i++) out[i] = FACES[FMAP[FACES.indexOf(s[ROT_PERM[i]])]];
  return out.join('');
}

function parseFacelets(s) {
  const c = idCube(), col = i => FACES[(i / 9) | 0];
  for (let i = 0; i < 8; i++) {
    let o = 0;
    while (s[CF[i * 3 + o]] !== 'U' && s[CF[i * 3 + o]] !== 'D') o++;
    const a = s[CF[i * 3 + o]], b = s[CF[i * 3 + (o + 1) % 3]], d = s[CF[i * 3 + (o + 2) % 3]];
    for (let j = 0; j < 8; j++)
      if (col(CF[j * 3]) === a && col(CF[j * 3 + 1]) === b && col(CF[j * 3 + 2]) === d) { c.cp[i] = j; c.co[i] = o; break; }
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EF[i * 2]], b = s[EF[i * 2 + 1]];
    for (let j = 0; j < 12; j++) {
      const ca = col(EF[j * 2]), cb = col(EF[j * 2 + 1]);
      if (a === ca && b === cb) { c.ep[i] = j; c.eo[i] = 0; break; }
      if (a === cb && b === ca) { c.ep[i] = j; c.eo[i] = 1; break; }
    }
  }
  return c;
}

// ---------------------------------------------------------------- Coordinates
const CNK = Array.from({ length: 13 }, () => new Int32Array(13));
for (let n = 0; n < 13; n++) {
  CNK[n][0] = CNK[n][n] = 1;
  for (let k = 1; k < n; k++) CNK[n][k] = CNK[n - 1][k - 1] + CNK[n - 1][k];
}

const getOri = (a, n, b) => { let v = 0; for (let i = 0; i < n - 1; i++) v = v * b + a[i]; return v; };
const setOri = (a, n, b, v) => { let s = 0; for (let i = n - 2; i >= 0; i--) { a[i] = v % b; s += a[i]; v = (v / b) | 0; } a[n - 1] = (b - (s % b)) % b; };

const getPerm = (a, o, n) => {
  let r = 0;
  for (let i = 0; i < n; i++) {
    let k = 0;
    const ai = a[o + i];
    for (let j = i + 1; j < n; j++) if (a[o + j] < ai) k++;
    r = r * (n - i) + k;
  }
  return r;
};
const setPerm = (a, o, n, r) => {
  const p = [];
  for (let i = 0; i < n; i++) p[i] = o + i;
  let f = 1;
  for (let i = 2; i < n; i++) f *= i;
  for (let i = 0; i < n; i++) {
    a[o + i] = p.splice((r / f) | 0, 1)[0];
    r %= f;
    if (n - 1 - i) f /= n - 1 - i;
  }
};

const getSlice = ep => {
  let r = 0, k = 4;
  for (let i = 0; i < 12 && k; i++) ep[i] >= 8 ? k-- : (r += CNK[11 - i][k - 1]);
  return 494 - r;
};
const setSlice = (ep, idx) => {
  let r = 494 - idx, k = 4, u = 0, s = 8;
  for (let i = 0; i < 12; i++) {
    const c = k ? CNK[11 - i][k - 1] : 0;
    if (k && r < c) { ep[i] = s++; k--; } else { r -= c; ep[i] = u++; }
  }
};

const TMP4 = new Uint8Array(4);
function getEdge4(ep, base) {
  let r = 0, k = 4, idx = 0;
  for (let i = 0; i < 12; i++) {
    const e = ep[i];
    if (e >= base && e < base + 4) {
      TMP4[idx++] = e - base;
      k--;
    } else if (k) {
      r += CNK[11 - i][k - 1];
    }
  }
  return (494 - r) * 24 + getPerm(TMP4, 0, 4);
}

function setEdge4(ep, coord) {
  let comb = (coord / 24) | 0;
  const perm = coord % 24;
  setPerm(TMP4, 0, 4, perm);
  let r = 494 - comb, k = 4, u = 0, idx = 0;
  for (let i = 0; i < 12; i++) {
    const c = k ? CNK[11 - i][k - 1] : 0;
    if (k && r < c) {
      ep[i] = 8 + TMP4[idx++];
      k--;
    } else {
      r -= c;
      ep[i] = u++;
    }
  }
}

// ---------------------------------------------------------------- Move & Pruning Tables
const G2 = new Uint8Array([0, 1, 2, 4, 7, 9, 10, 11, 13, 16]);
const G2_INV_MI = new Uint8Array([2, 1, 0, 3, 4, 7, 6, 5, 8, 9]);
const G2_FACE = new Uint8Array(10);
for (let i = 0; i < 10; i++) G2_FACE[i] = (G2[i] / 3) | 0;
const NON_G2 = new Uint8Array([3, 5, 6, 8, 12, 14, 15, 17]);
const NON_G2_FACE = new Uint8Array(8);
for (let i = 0; i < 8; i++) NON_G2_FACE[i] = (NON_G2[i] / 3) | 0;

const P1_NEXT = Array.from({ length: 7 }, (_, idx) => {
  const lf = idx - 1;
  const arr = [];
  for (let m = 0; m < 18; m++) {
    const f = MOVE_FACE[m];
    if (lf >= 0 && (f === lf || f === lf - 3)) continue;
    arr.push(m);
  }
  return new Uint8Array(arr);
});
const P2_NEXT = Array.from({ length: 7 }, (_, idx) => {
  const lf = idx - 1;
  const arr = [];
  for (let mi = 0; mi < 10; mi++) {
    const f = G2_FACE[mi];
    if (lf >= 0 && (f === lf || f === lf - 3)) continue;
    arr.push(mi);
  }
  return new Uint8Array(arr);
});
const NON_G2_ALLOWED = new Uint8Array(7);
for (let idx = 0; idx < 7; idx++) {
  const lf = idx - 1;
  let mask = 0;
  for (let k = 0; k < 8; k++) {
    const f = NON_G2_FACE[k];
    if (lf >= 0 && (f === lf || f === lf - 3)) continue;
    mask |= 1 << k;
  }
  NON_G2_ALLOWED[idx] = mask;
}

function buildMT18(n, setFn, getFn) {
  const t = new Uint16Array(n * 18), c = idCube();
  for (let i = 0; i < n; i++) {
    setFn(c, i);
    const row = i * 18;
    for (let f = 0; f < 6; f++) {
      for (let p = 0; p < 3; p++) { turnFace(c, f); t[row + f * 3 + p] = getFn(c); }
      turnFace(c, f);
    }
  }
  return t;
}

function buildMT10(n, setFn, getFn) {
  const t = new Uint16Array(n * 10), c = idCube();
  for (let i = 0; i < n; i++) {
    setFn(c, i);
    const row = i * 10;
    let k = 0;
    for (let f = 0; f < 6; f++) {
      if (f % 3 === 0) {
        for (let p = 0; p < 3; p++) { turnFace(c, f); t[row + k++] = getFn(c); }
        turnFace(c, f);
      } else {
        turnFace(c, f); turnFace(c, f);
        t[row + k++] = getFn(c);
        turnFace(c, f); turnFace(c, f);
      }
    }
  }
  return t;
}

// Single compact shared BFS queue (4.4 MB, reused for prTS/FS/CS/ES/TF/symPrun, then released!)
let sharedQ = new Int32Array(1100000);

function buildPrune1(n, M, mt) {
  const p = new Uint8Array(n).fill(255);
  let h = 0, tl = 0;
  p[0] = 0; sharedQ[tl++] = 0;
  while (h < tl && tl < n) {
    const cur = sharedQ[h++], d = p[cur] + 1, row = cur * M;
    for (let m = 0; m < M; m++) {
      const nx = mt[row + m];
      if (p[nx] === 255) { p[nx] = d; sharedQ[tl++] = nx; }
    }
  }
  return p;
}

function buildPrune(nA, nB, M, mtA, mtB) {
  const N = nA * nB, p = new Uint8Array(N).fill(255);
  let h = 0, tl = 0;
  p[0] = 0; sharedQ[tl++] = 0;
  while (h < tl && tl < N) {
    const cur = sharedQ[h++], d = p[cur] + 1;
    const aM = ((cur / nB) | 0) * M, bM = (cur % nB) * M;
    for (let m = 0; m < M; m++) {
      const nx = mtA[aM + m] * nB + mtB[bM + m];
      if (p[nx] === 255) { p[nx] = d; sharedQ[tl++] = nx; }
    }
  }
  return p;
}

// Low-RAM Twist x Flip builder: forward BFS for d=0..6 (<500k states in sharedQ), reverse scan for d=7+!
function buildPruneTF(mtTw, mtFl) {
  const N = 2187 * 2048;
  const p = new Uint8Array(N).fill(255);
  let h = 0, tl = 0, total = 1;
  p[0] = 0; sharedQ[tl++] = 0;
  let curDepth = 0, levelEnd = 1;
  while (h < tl) {
    if (h === levelEnd) {
      curDepth++;
      levelEnd = tl;
      if (curDepth >= 6) break; // queue has d<=6 (~400k states, well inside 1.1M)
    }
    const cur = sharedQ[h++];
    const nd = curDepth + 1;
    const tw18 = (cur >>> 11) * 18, fl18 = (cur & 2047) * 18;
    for (let m = 0; m < 18; m++) {
      const nx = (mtTw[tw18 + m] << 11) | mtFl[fl18 + m];
      if (p[nx] === 255) {
        p[nx] = nd;
        total++;
        if (nd < 6) sharedQ[tl++] = nx;
      }
    }
  }
  // Reverse scan for d = 6, 7, 8, ... (marks d+1, zero queue memory!)
  for (let d = 6; total < N; d++) {
    let added = 0;
    const nd = d + 1;
    for (let tw = 0; tw < 2187; tw++) {
      const tw18 = tw * 18, row = tw << 11;
      for (let fl = 0; fl < 2048; fl++) {
        const idx = row | fl;
        if (p[idx] !== 255) continue;
        const fl18 = fl * 18;
        for (let m = 0; m < 18; m++) {
          if (p[(mtTw[tw18 + m] << 11) | mtFl[fl18 + m]] === d) {
            p[idx] = nd;
            added++;
            break;
          }
        }
      }
    }
    total += added;
    if (added === 0) break;
  }
  return p;
}

const mtTwist = buildMT18(2187, (c, i) => setOri(c.co, 8, 3, i), c => getOri(c.co, 8, 3));
const mtFlip  = buildMT18(2048, (c, i) => setOri(c.eo, 12, 2, i), c => getOri(c.eo, 12, 2));
const mtEdge4 = buildMT18(11880, (c, i) => setEdge4(c.ep, i), c => getEdge4(c.ep, 8));

const mtSlice = new Uint16Array(495 * 18);
for (let s = 0; s < 495; s++) {
  const src = s * 24 * 18, dst = s * 18;
  for (let m = 0; m < 18; m++) mtSlice[dst + m] = (mtEdge4[src + m] / 24) | 0;
}
const mtSP = new Uint16Array(24 * 10);
for (let sp = 0; sp < 24; sp++) {
  const src = sp * 18, dst = sp * 10;
  for (let mi = 0; mi < 10; mi++) mtSP[dst + mi] = mtEdge4[src + G2[mi]];
}

const mtCP18 = buildMT18(40320, (c, i) => setPerm(c.cp, 0, 8, i), c => getPerm(c.cp, 0, 8));
const mtCP = new Uint16Array(40320 * 10);
for (let cp = 0; cp < 40320; cp++) {
  const src = cp * 18, dst = cp * 10;
  for (let mi = 0; mi < 10; mi++) mtCP[dst + mi] = mtCP18[src + G2[mi]];
}
const mtEP = buildMT10(40320, (c, i) => setPerm(c.ep, 0, 8, i), c => getPerm(c.ep, 0, 8));

const u4CombTo70 = new Int8Array(495).fill(-1);
const mergeUD = new Uint16Array(70 * 24 * 24);
{
  let idx70 = 0;
  const slotsU = new Uint8Array(4), slotsD = new Uint8Array(4);
  const pU = new Uint8Array(4), pD = new Uint8Array(4), ep8 = new Uint8Array(8);
  for (let comb = 0; comb < 495; comb++) {
    let r = 494 - comb, k = 4, uCnt = 0, dCnt = 0, ok = true;
    for (let i = 0; i < 12; i++) {
      const c = k ? CNK[11 - i][k - 1] : 0;
      if (k && r < c) {
        if (i >= 8) { ok = false; break; }
        slotsU[uCnt++] = i;
        k--;
      } else {
        r -= c;
        if (i < 8) slotsD[dCnt++] = i;
      }
    }
    if (!ok) continue;
    u4CombTo70[comb] = idx70;
    for (let pu = 0; pu < 24; pu++) {
      setPerm(pU, 0, 4, pu);
      for (let j = 0; j < 4; j++) ep8[slotsU[j]] = pU[j];
      const base = (idx70 * 24 + pu) * 24;
      for (let pd = 0; pd < 24; pd++) {
        setPerm(pD, 0, 4, pd);
        for (let j = 0; j < 4; j++) ep8[slotsD[j]] = 4 + pD[j];
        mergeUD[base + pd] = getPerm(ep8, 0, 8);
      }
    }
    idx70++;
  }
}

const prSlice = buildPrune1(495, 18, mtSlice);
const prTwist = buildPrune1(2187, 18, mtTwist);
const prFlip  = buildPrune1(2048, 18, mtFlip);

const SL1_MASK = new Uint8Array(495);
const TW1_MASK = new Uint8Array(2187);
const FL1_MASK = new Uint8Array(2048);
for (let s = 0; s < 495; s++) {
  let mask = 0;
  for (let k = 0; k < 8; k++) if (mtSlice[s * 18 + NON_G2[k]] === 0) mask |= 1 << k;
  SL1_MASK[s] = mask;
}
for (let t = 0; t < 2187; t++) {
  let mask = 0;
  for (let k = 0; k < 8; k++) if (mtTwist[t * 18 + NON_G2[k]] === 0) mask |= 1 << k;
  TW1_MASK[t] = mask;
}
for (let f = 0; f < 2048; f++) {
  let mask = 0;
  for (let k = 0; k < 8; k++) if (mtFlip[f * 18 + NON_G2[k]] === 0) mask |= 1 << k;
  FL1_MASK[f] = mask;
}

const prTS = buildPrune(2187, 495, 18, mtTwist, mtSlice);
const prFS = buildPrune(2048, 495, 18, mtFlip, mtSlice);
const prTF = buildPruneTF(mtTwist, mtFlip);
const prCS = buildPrune(40320, 24, 10, mtCP, mtSP);
const prES = buildPrune(40320, 24, 10, mtEP, mtSP);

// ---------------------------------------------------------------- M4 D4h 16-Symmetry Phase 1 Table (2-bit packed: <=6 -> 0, 7 -> 1, 8 -> 2, >=9 -> 3; 35.2 MB!)
const twistConj = new Uint16Array(2187 * 16);
const fsToSym32 = new Uint32Array(495 * 2048).fill(0xffffffff);
const symPrun   = new Uint8Array(((64430 * 2187) + 3) >>> 2).fill(0xff);

(function buildD4hSymPrun() {
  function applyD4hVec(v, s) {
    let [x, y, z] = v;
    if (s & 1) x = -x;
    const b = (s >> 1) & 3;
    for (let i = 0; i < b; i++) { const nx = -z, nz = x; x = nx; z = nz; }
    if (s & 8) { x = -x; y = -y; }
    return [x, y, z];
  }

  const symFacePerm = Array.from({ length: 16 }, () => new Uint8Array(54));
  const symInv = new Uint8Array(16);
  for (let s = 0; s < 16; s++) {
    for (let idx = 0; idx < 54; idx++) {
      const [p, N] = POS3D[idx];
      const rp = applyD4hVec(p, s), rN = applyD4hVec(N, s);
      const dst = POS3D.findIndex(([q, M]) => vecEq(q, rp) && vecEq(M, rN));
      symFacePerm[s][dst] = idx;
    }
    for (let r = 0; r < 16; r++) {
      if ([[1,0,0],[0,1,0],[0,0,1]].every(v => vecEq(applyD4hVec(applyD4hVec(v, s), r), v))) {
        symInv[s] = r; break;
      }
    }
  }

  const cSlotDst = Array.from({ length: 16 }, () => new Uint8Array(8));
  const eSlotDst = Array.from({ length: 16 }, () => new Uint8Array(12));
  const eSlotFlipUD = Array.from({ length: 16 }, () => new Uint8Array(12));
  const eSlotFlipSL = Array.from({ length: 16 }, () => new Uint8Array(12));
  const invPerm = new Uint8Array(54);

  for (let s = 0; s < 16; s++) {
    const perm = symFacePerm[s];
    for (let dst = 0; dst < 54; dst++) invPerm[perm[dst]] = dst;
    for (let i = 0; i < 8; i++) {
      const dstSticker = invPerm[CF[i * 3]];
      for (let j = 0; j < 8; j++) if (CF[j * 3] === dstSticker) { cSlotDst[s][i] = j; break; }
    }
    const bOdd = (s >> 1) & 1;
    for (let i = 0; i < 12; i++) {
      const d0 = invPerm[EF[i * 2]], d1 = invPerm[EF[i * 2 + 1]];
      for (let j = 0; j < 12; j++) {
        if (EF[j * 2] === d0 && EF[j * 2 + 1] === d1) {
          eSlotDst[s][i] = j; eSlotFlipUD[s][i] = 0; eSlotFlipSL[s][i] = bOdd; break;
        }
        if (EF[j * 2] === d1 && EF[j * 2 + 1] === d0) {
          eSlotDst[s][i] = j; eSlotFlipUD[s][i] = 1; eSlotFlipSL[s][i] = 1 ^ bOdd; break;
        }
      }
    }
  }

  const co = new Uint8Array(8), nco = new Uint8Array(8);
  for (let t = 0; t < 2187; t++) {
    setOri(co, 8, 3, t);
    const base = t << 4;
    for (let s = 0; s < 16; s++) {
      const dstMap = cSlotDst[s], sign = (s & 1) ? 2 : 1;
      for (let i = 0; i < 8; i++) nco[dstMap[i]] = (co[i] * sign) % 3;
      twistConj[base | s] = getOri(nco, 8, 3);
    }
  }

  const flipPerm = new Uint16Array(2048 * 16);
  const eo = new Uint8Array(12), neo = new Uint8Array(12);
  for (let fl = 0; fl < 2048; fl++) {
    setOri(eo, 12, 2, fl);
    const base = fl << 4;
    for (let s = 0; s < 16; s++) {
      const dstMap = eSlotDst[s];
      for (let i = 0; i < 12; i++) neo[dstMap[i]] = eo[i];
      flipPerm[base | s] = getOri(neo, 12, 2);
    }
  }

  const sliceConj = new Uint16Array(495 * 16);
  const sliceFlipXor = new Uint16Array(495 * 16);
  const ep = new Uint8Array(12), nep = new Uint8Array(12);
  for (let sl = 0; sl < 495; sl++) {
    setSlice(ep, sl);
    const base = sl << 4;
    for (let s = 0; s < 16; s++) {
      const dstMap = eSlotDst[s], fUD = eSlotFlipUD[s], fSL = eSlotFlipSL[s];
      for (let i = 0; i < 12; i++) {
        const d = dstMap[i], isSl = ep[i] >= 8;
        nep[d] = isSl ? 8 : 0;
        neo[d] = isSl ? fSL[i] : fUD[i];
      }
      sliceConj[base | s] = getSlice(nep);
      sliceFlipXor[base | s] = getOri(neo, 12, 2);
    }
  }

  const symClassToFS = new Int32Array(64430);
  const selfSymMask = new Uint16Array(64430);
  let numClasses = 0;
  for (let sl = 0; sl < 495; sl++) {
    const sl16 = sl << 4;
    for (let fl = 0; fl < 2048; fl++) {
      const fs = (sl << 11) | fl;
      if (fsToSym32[fs] !== 0xffffffff) continue;
      const sc = numClasses++;
      symClassToFS[sc] = fs;
      const fl16 = fl << 4;
      let smask = 0;
      for (let s = 0; s < 16; s++) {
        const nsl = sliceConj[sl16 | s];
        const nfl = flipPerm[fl16 | s] ^ sliceFlipXor[sl16 | s];
        const nfs = (nsl << 11) | nfl;
        if (nfs === fs) smask |= 1 << s;
        if (fsToSym32[nfs] === 0xffffffff) fsToSym32[nfs] = (sc << 4) | symInv[s];
      }
      selfSymMask[sc] = smask;
    }
  }

  let qh = 0, qt = 0;
  symPrun[0] &= 0xfc; // idx 0 -> code 0 (d <= 6)
  sharedQ[qt++] = 0;
  let curDepth = 0, levelEnd = 1;

  while (qh < qt) {
    if (qh === levelEnd) {
      curDepth++;
      levelEnd = qt;
      if (curDepth >= 8) break;
    }
    const cur = sharedQ[qh++];
    const nd = curDepth + 1;
    const code = nd <= 6 ? 0 : (nd - 6); // <=6 -> 0, 7 -> 1, 8 -> 2
    const sc = (cur / 2187) | 0;
    const tw = cur - sc * 2187;
    const repFS = symClassToFS[sc];
    const sl18 = (repFS >>> 11) * 18;
    const fl18 = (repFS & 2047) * 18;
    const tw18 = tw * 18;

    for (let m = 0; m < 18; m++) {
      const nsl = mtSlice[sl18 + m];
      const nfl = mtFlip[fl18 + m];
      const packed = fsToSym32[(nsl << 11) | nfl];
      const nsc = packed >>> 4;
      const nsi = packed & 15;
      const nctw = twistConj[(mtTwist[tw18 + m] << 4) | nsi];
      const nidx = nsc * 2187 + nctw;
      const b = nidx >>> 2;
      const shift = (nidx & 3) << 1;
      if (((symPrun[b] >>> shift) & 3) === 3) {
        symPrun[b] = (symPrun[b] & ~(3 << shift)) | (code << shift);
        if (nd < 8) sharedQ[qt++] = nidx;
        const sm = selfSymMask[nsc];
        if (sm !== 1) {
          const base = nctw << 4;
          const nsc2187 = nsc * 2187;
          for (let s = 1; s < 16; s++) {
            if (!(sm & (1 << s))) continue;
            const sidx = nsc2187 + twistConj[base | s];
            const sb = sidx >>> 2;
            const ss = (sidx & 3) << 1;
            if (((symPrun[sb] >>> ss) & 3) === 3) {
              symPrun[sb] = (symPrun[sb] & ~(3 << ss)) | (code << ss);
            }
          }
        }
      }
    }
  }
})();

sharedQ = null;

// ---------------------------------------------------------------- M3 P2_BALL: Exact Phase 2 hash table (d2 <= 7, 902,070 states)
const P2_SIZE = 1 << 21; // 2,097,152 slots (43% load factor)
const P2_MASK = P2_SIZE - 1;
const p2KeyLo = new Uint32Array(P2_SIZE);
const p2KeyCp = new Uint16Array(P2_SIZE);
const p2Val   = new Uint8Array(P2_SIZE);

(function buildP2Ball() {
  const MAX_Q = 150000;
  const qCp = new Uint16Array(MAX_Q);
  const qEp = new Uint16Array(MAX_Q);
  const qSp = new Uint8Array(MAX_Q);
  const qD  = new Uint8Array(MAX_Q);
  let qh = 0, qt = 0;

  {
    let h = (Math.imul(0, 2654435761) ^ Math.imul(1, 2246822519)) >>> 0;
    let idx = (h ^ (h >>> 11)) & P2_MASK;
    p2KeyLo[idx] = 24;
    p2KeyCp[idx] = 0;
    p2Val[idx] = 15;
    qCp[qt] = 0; qEp[qt] = 0; qSp[qt] = 0; qD[qt] = 0; qt++;
  }

  while (qh < qt) {
    const cp = qCp[qh], ep = qEp[qh], sp = qSp[qh], nd = qD[qh] + 1;
    qh++;
    const cp10 = cp * 10, ep10 = ep * 10, sp10 = sp * 10;
    const ndShift = nd << 4;
    for (let mi = 0; mi < 10; mi++) {
      const ncp = mtCP[cp10 + mi];
      const nep = mtEP[ep10 + mi];
      const nsp = mtSP[sp10 + mi];
      const lo = (nep + 1) * 24 + nsp;
      let h = (Math.imul(ncp * 24 + nsp, 2654435761) ^ Math.imul(nep + 1, 2246822519)) >>> 0;
      let idx = (h ^ (h >>> 11)) & P2_MASK;
      for (;;) {
        const curLo = p2KeyLo[idx];
        if (curLo === 0) {
          p2KeyLo[idx] = lo;
          p2KeyCp[idx] = ncp;
          p2Val[idx] = ndShift | G2_INV_MI[mi];
          if (nd < 7) {
            qCp[qt] = ncp; qEp[qt] = nep; qSp[qt] = nsp; qD[qt] = nd; qt++;
          }
          break;
        }
        if (curLo === lo && p2KeyCp[idx] === ncp) break;
        idx = (idx + 1) & P2_MASK;
      }
    }
  }
})();

function p2Lookup(cp, ep, sp) {
  const lo = (ep + 1) * 24 + sp;
  let h = (Math.imul(cp * 24 + sp, 2654435761) ^ Math.imul(ep + 1, 2246822519)) >>> 0;
  let idx = (h ^ (h >>> 11)) & P2_MASK;
  for (;;) {
    const curLo = p2KeyLo[idx];
    if (curLo === 0) return 255;
    if (curLo === lo && p2KeyCp[idx] === cp) return p2Val[idx];
    idx = (idx + 1) & P2_MASK;
  }
}

function p2Reconstruct(cp, ep, sp, val, outPos) {
  const dRem = val >>> 4;
  let curCp = cp, curEp = ep, curSp = sp, curVal = val;
  for (let step = 0; step < dRem; step++) {
    const bmi = curVal & 15;
    PATH[outPos + step] = G2[bmi];
    curCp = mtCP[curCp * 10 + bmi];
    curEp = mtEP[curEp * 10 + bmi];
    curSp = mtSP[curSp * 10 + bmi];
    if (step + 1 < dRem) curVal = p2Lookup(curCp, curEp, curSp);
  }
  return outPos + dRem;
}

// ---------------------------------------------------------------- M4 + M5 (54-View: 6 Normal + 48 1-Move G1-Sandwich)
const PATH = new Int8Array(40);
const CP_STACK = new Uint16Array(24);
const S4_STACK = new Uint16Array(24);
const OPTIMAL_STOP_LEN = 14; // min possible par is 16 - 2 = 14 (1000 pts guaranteed)
const MAX_D1 = 14;
const W_TOTAL_MAX = 23000000; // Calibrated for ~24-28s total wall time (< 35s hard limit)

let globalW = 0;

function makeView(viewIdx, ax, inv, preMove, postMove, vc) {
  const tw0 = getOri(vc.co, 8, 3);
  const fl0 = getOri(vc.eo, 12, 2);
  const s4_0 = getEdge4(vc.ep, 8);
  const sl0 = (s4_0 / 24) | 0;
  const cp0 = getPerm(vc.cp, 0, 8);
  const u4_0 = getEdge4(vc.ep, 0);
  const d4_0 = getEdge4(vc.ep, 4);
  const packed = fsToSym32[(sl0 << 11) | fl0];
  const symIdx = (packed >>> 4) * 2187 + twistConj[(tw0 << 4) | (packed & 15)];
  const v2 = (symPrun[symIdx >>> 2] >>> ((symIdx & 3) << 1)) & 3;
  const hSym = v2 ? (v2 + 6) : 0;
  const h0 = Math.max(prTS[tw0 * 495 + sl0], prFS[fl0 * 495 + sl0], prTF[(tw0 << 11) | fl0], hSym);
  return {
    viewIdx,
    ax, inv,
    preMove, postMove,
    extraLen: (preMove >= 0 || postMove >= 0) ? 1 : 0,
    tw0, fl0, sl0, s4_0, cp0, u4_0, d4_0,
    h0,
    nextD1: h0,
  };
}

function createTask(index, id, origFacelets) {
  const task = {
    index,
    id,
    origFacelets,
    bestSol: null,
    bestLen: 30,
    done: false,
    views: [],
  };
  if (verifyOnFacelets(origFacelets, [])) {
    task.bestSol = [];
    task.bestLen = 0;
    task.done = true;
    return task;
  }
  let s = origFacelets;
  let vi = 0;
  for (let ax = 0; ax < 3; ax++) {
    const c = parseFacelets(s);
    const cInv = invertCube(c);
    // 2 Normal views (fwd & inv)
    task.views.push(makeView(vi++, ax, 0, -1, -1, c));
    task.views.push(makeView(vi++, ax, 1, -1, -1, cInv));
    // 16 1-move G1-Sandwich views on this axis (8 pre-moves on inv, 8 post-moves on fwd)
    for (let k = 0; k < 8; k++) {
      const m = NON_G2[k];
      // Pre-move A = m: S = [A, ...T] where T solves (c * A) via inv=1
      const cA = applyMove(cloneCube(c), m);
      task.views.push(makeView(vi++, ax, 1, m, -1, invertCube(cA)));
      // Post-move B = m: S = [...T, B] where T solves (B * c) = (c^{-1} * B^{-1})^{-1} via inv=0
      const invB = MOVE_FACE[m] * 3 + (2 - (m % 3));
      const cInvB = applyMove(cloneCube(cInv), invB);
      task.views.push(makeView(vi++, ax, 0, -1, m, invertCube(cInvB)));
    }
    s = rotFacelets(s);
  }
  // Keep 6 normal views sorted by h0 at front, followed by 48 sandwich views sorted by h0
  task.views.sort((a, b) => (a.extraLen - b.extraLen) || (a.h0 - b.h0) || (a.viewIdx - b.viewIdx));
  return task;
}

function tryAccept(task, len, v) {
  let sol = Array.from(PATH.subarray(0, len));
  if (v.inv) {
    sol.reverse();
    for (let i = 0; i < sol.length; i++) sol[i] = MOVE_FACE[sol[i]] * 3 + (2 - (sol[i] % 3));
  }
  if (v.preMove >= 0) sol.unshift(v.preMove);
  if (v.postMove >= 0) sol.push(v.postMove);
  for (let k = 0; k < v.ax; k++) {
    for (let i = 0; i < sol.length; i++) sol[i] = INV_FMAP[MOVE_FACE[sol[i]]] * 3 + (sol[i] % 3);
  }
  sol = canonicalMerge(sol);
  if (sol.length < task.bestLen && verifyOnFacelets(task.origFacelets, sol)) {
    task.bestSol = sol;
    task.bestLen = sol.length;
    if (task.bestLen <= OPTIMAL_STOP_LEN) task.done = true;
    return true;
  }
  return false;
}

function searchViewLayer(task, v, d1, maxD2Cap, workLimit, stopOnFirst) {
  const extraLen = v.extraLen;
  if (task.done || d1 + extraLen >= task.bestLen) return true;
  const { tw0, fl0, sl0, s4_0, cp0, u4_0, d4_0 } = v;
  let aborted = false;
  let clamped = false;
  let p2HitLen = -1;

  CP_STACK[0] = cp0;
  S4_STACK[0] = s4_0;
  let cpValid = 0;

  function p2Deep(d, g, cp, ep, sp, lf) {
    if (++globalW > workLimit) { aborted = true; return false; }
    const g1 = g - 1;
    const cp10 = cp * 10, ep10 = ep * 10, sp10 = sp * 10;
    const nexts = P2_NEXT[lf + 1];
    if (g1 === 7) {
      for (let i = 0; i < nexts.length; i++) {
        const mi = nexts[i];
        const nsp = mtSP[sp10 + mi];
        const ncp = mtCP[cp10 + mi];
        if (prCS[ncp * 24 + nsp] > 7) continue;
        const nep = mtEP[ep10 + mi];
        if (prES[nep * 24 + nsp] > 7) continue;
        globalW += 2;
        const val = p2Lookup(ncp, nep, nsp);
        if (val !== 255 && (val >>> 4) <= 7) {
          PATH[d] = G2[mi];
          p2HitLen = p2Reconstruct(ncp, nep, nsp, val, d + 1);
          return true;
        }
      }
      return false;
    }
    for (let i = 0; i < nexts.length; i++) {
      const mi = nexts[i];
      const nsp = mtSP[sp10 + mi];
      const ncp = mtCP[cp10 + mi];
      if (prCS[ncp * 24 + nsp] > g1) continue;
      const nep = mtEP[ep10 + mi];
      if (prES[nep * 24 + nsp] > g1) continue;
      PATH[d] = G2[mi];
      if (p2Deep(d + 1, g1, ncp, nep, nsp, G2_FACE[mi])) return true;
      if (aborted) return false;
    }
    return false;
  }

  function startP2(depth) {
    if (task.done || depth + extraLen >= task.bestLen) return;
    globalW++;
    // Lazy incremental prefix update for (cp, s4) -> 6x fewer mtCP18/mtEdge4 reads!
    let cp = CP_STACK[cpValid], s4 = S4_STACK[cpValid];
    for (let i = cpValid; i < depth; i++) {
      const m = PATH[i];
      cp = mtCP18[cp * 18 + m];
      s4 = mtEdge4[s4 * 18 + m];
      CP_STACK[i + 1] = cp;
      S4_STACK[i + 1] = s4;
    }
    cpValid = depth;

    const sp = s4;
    const hCS = prCS[cp * 24 + sp];
    const allowedD2 = task.bestLen - 1 - extraLen - depth;
    const effMaxD2 = allowedD2 < maxD2Cap ? allowedD2 : maxD2Cap;
    if (effMaxD2 < allowedD2) clamped = true;
    if (hCS > effMaxD2) return;

    let u4 = u4_0, d4 = d4_0;
    for (let i = 0; i < depth; i++) {
      const m = PATH[i];
      u4 = mtEdge4[u4 * 18 + m];
      d4 = mtEdge4[d4 * 18 + m];
    }
    const u70 = u4CombTo70[(u4 / 24) | 0];
    const ep = mergeUD[(u70 * 24 + (u4 % 24)) * 24 + (d4 % 24)];
    const hES = prES[ep * 24 + sp];
    const h = hCS > hES ? hCS : hES;
    if (h > effMaxD2) return;

    if (h <= 7) {
      globalW += 2;
      const val = p2Lookup(cp, ep, sp);
      if (val !== 255) {
        const d2 = val >>> 4;
        if (d2 <= effMaxD2 && depth + d2 + extraLen < task.bestLen) {
          const totalLen = p2Reconstruct(cp, ep, sp, val, depth);
          tryAccept(task, totalLen, v);
        }
        return;
      }
      if (effMaxD2 <= 7) return;
    }

    const lastFace = depth ? MOVE_FACE[PATH[depth - 1]] : -1;
    const cp10 = cp * 10, ep10 = ep * 10, sp10 = sp * 10;
    if (h <= 8) {
      for (let mi = 0; mi < 10; mi++) {
        if (G2_FACE[mi] === lastFace) continue;
        const nsp = mtSP[sp10 + mi];
        const ncp = mtCP[cp10 + mi];
        if (prCS[ncp * 24 + nsp] > 7) continue;
        const nep = mtEP[ep10 + mi];
        if (prES[nep * 24 + nsp] > 7) continue;
        globalW += 2;
        const val = p2Lookup(ncp, nep, nsp);
        if (val !== 255 && (val >>> 4) <= 7) {
          PATH[depth] = G2[mi];
          const totalLen = p2Reconstruct(ncp, nep, nsp, val, depth + 1);
          tryAccept(task, totalLen, v);
          return;
        }
      }
      if (effMaxD2 <= 8) return;
    }

    const startD2 = h > 9 ? h : 9;
    for (let d2 = startD2; d2 <= effMaxD2 && depth + d2 + extraLen < task.bestLen; d2++) {
      const g1 = d2 - 1;
      for (let mi = 0; mi < 10; mi++) {
        const f = G2_FACE[mi];
        if (f === lastFace) continue;
        const nsp = mtSP[sp10 + mi];
        const ncp = mtCP[cp10 + mi];
        if (prCS[ncp * 24 + nsp] > g1) continue;
        const nep = mtEP[ep10 + mi];
        if (prES[nep * 24 + nsp] > g1) continue;
        PATH[depth] = G2[mi];
        if (p2Deep(depth + 1, g1, ncp, nep, nsp, f)) {
          tryAccept(task, p2HitLen, v);
          return;
        }
        if (aborted) return;
      }
    }
  }

  function p1(d, g, tw, fl, sl, lf) {
    if (++globalW > workLimit) { aborted = true; return; }
    const tw18 = tw * 18, fl18 = fl * 18, sl18 = sl * 18;
    const nexts = P1_NEXT[lf + 1];

    if (g === 2) {
      for (let i = 0; i < nexts.length; i++) {
        const m = nexts[i];
        const nsl = mtSlice[sl18 + m];
        let mask = SL1_MASK[nsl];
        if (!mask) continue;
        const ntw = mtTwist[tw18 + m];
        mask &= TW1_MASK[ntw];
        if (!mask) continue;
        const nfl = mtFlip[fl18 + m];
        mask &= FL1_MASK[nfl];
        if (!mask) continue;
        const f = MOVE_FACE[m];
        mask &= NON_G2_ALLOWED[f + 1];
        if (!mask) continue;
        PATH[d] = m;
        if (d < cpValid) cpValid = d;
        for (let k = 0; k < 8; k++) {
          if (!(mask & (1 << k))) continue;
          PATH[d + 1] = NON_G2[k];
          if (d + 1 < cpValid) cpValid = d + 1;
          startP2(d + 2);
          if (aborted || task.done || d + 2 + extraLen >= task.bestLen || (stopOnFirst && task.bestSol !== null)) return;
        }
      }
      return;
    }

    const g1 = g - 1;
    if (g1 <= 5) {
      // At g1 = 2..5: L1/L2/L3 prunes are super fast; skip 35MB symPrun DRAM reads!
      for (let i = 0; i < nexts.length; i++) {
        const m = nexts[i];
        const nsl = mtSlice[sl18 + m];
        if (prSlice[nsl] > g1) continue;
        const ntw = mtTwist[tw18 + m];
        if (prTwist[ntw] > g1) continue;
        if (prTS[ntw * 495 + nsl] > g1) continue;
        const nfl = mtFlip[fl18 + m];
        if (prFlip[nfl] > g1) continue;
        if (prFS[nfl * 495 + nsl] > g1) continue;
        if (prTF[(ntw << 11) | nfl] > g1) continue;
        if (nsl === 0 && ntw === 0 && nfl === 0) continue;
        PATH[d] = m;
        if (d < cpValid) cpValid = d;
        p1(d + 1, g1, ntw, nfl, nsl, MOVE_FACE[m]);
        if (aborted || task.done || d + g + extraLen >= task.bestLen || (stopOnFirst && task.bestSol !== null)) return;
      }
    } else if (g1 === 6) {
      // At g1 = 6: L1 + L2 + L3 + 2-bit symPrun (code > 0 means d >= 7 > 6!)
      for (let i = 0; i < nexts.length; i++) {
        const m = nexts[i];
        const nsl = mtSlice[sl18 + m];
        if (prSlice[nsl] > 6) continue;
        const ntw = mtTwist[tw18 + m];
        if (prTS[ntw * 495 + nsl] > 6) continue;
        const nfl = mtFlip[fl18 + m];
        if (prFlip[nfl] > 6) continue;
        if (prFS[nfl * 495 + nsl] > 6) continue;
        if (prTF[(ntw << 11) | nfl] > 6) continue;
        if (nsl === 0 && ntw === 0 && nfl === 0) continue;
        const packed = fsToSym32[(nsl << 11) | nfl];
        const idx = (packed >>> 4) * 2187 + twistConj[(ntw << 4) | (packed & 15)];
        if (((symPrun[idx >>> 2] >>> ((idx & 3) << 1)) & 3) > 0) continue;
        PATH[d] = m;
        if (d < cpValid) cpValid = d;
        p1(d + 1, 6, ntw, nfl, nsl, MOVE_FACE[m]);
        if (aborted || task.done || d + 7 + extraLen >= task.bestLen || (stopOnFirst && task.bestSol !== null)) return;
      }
    } else if (g1 <= 8) {
      // At g1 = 7..8: prTS/prFS/prTF + 2-bit symPrun (thr = 1 for g1=7, thr = 2 for g1=8)
      const thr = g1 - 6;
      for (let i = 0; i < nexts.length; i++) {
        const m = nexts[i];
        const nsl = mtSlice[sl18 + m];
        const ntw = mtTwist[tw18 + m];
        if (prTS[ntw * 495 + nsl] > g1) continue;
        const nfl = mtFlip[fl18 + m];
        if (prFS[nfl * 495 + nsl] > g1) continue;
        if (prTF[(ntw << 11) | nfl] > g1) continue;
        if (nsl === 0 && ntw === 0 && nfl === 0) continue;
        const packed = fsToSym32[(nsl << 11) | nfl];
        const idx = (packed >>> 4) * 2187 + twistConj[(ntw << 4) | (packed & 15)];
        if (((symPrun[idx >>> 2] >>> ((idx & 3) << 1)) & 3) > thr) continue;
        PATH[d] = m;
        if (d < cpValid) cpValid = d;
        p1(d + 1, g1, ntw, nfl, nsl, MOVE_FACE[m]);
        if (aborted || task.done || d + g + extraLen >= task.bestLen || (stopOnFirst && task.bestSol !== null)) return;
      }
    } else {
      // At g1 >= 9: symPrun maxes at 9, so skip symPrun completely
      for (let i = 0; i < nexts.length; i++) {
        const m = nexts[i];
        const nsl = mtSlice[sl18 + m];
        const ntw = mtTwist[tw18 + m];
        if (prTS[ntw * 495 + nsl] > g1) continue;
        const nfl = mtFlip[fl18 + m];
        if (prFS[nfl * 495 + nsl] > g1) continue;
        if (prTF[(ntw << 11) | nfl] > g1) continue;
        if (nsl === 0 && ntw === 0 && nfl === 0) continue;
        PATH[d] = m;
        if (d < cpValid) cpValid = d;
        p1(d + 1, g1, ntw, nfl, nsl, MOVE_FACE[m]);
        if (aborted || task.done || d + g + extraLen >= task.bestLen || (stopOnFirst && task.bestSol !== null)) return;
      }
    }
  }

  if (d1 === 0) {
    startP2(0);
  } else if (d1 === 1) {
    const mask = SL1_MASK[sl0] & TW1_MASK[tw0] & FL1_MASK[fl0];
    if (mask) {
      for (let k = 0; k < 8; k++) {
        if (!(mask & (1 << k))) continue;
        PATH[0] = NON_G2[k];
        cpValid = 0;
        startP2(1);
        if (aborted || task.done || 1 + extraLen >= task.bestLen || (stopOnFirst && task.bestSol !== null)) break;
      }
    }
  } else {
    p1(0, d1, tw0, fl0, sl0, -1);
  }

  return !aborted && !clamped && !(stopOnFirst && task.bestSol !== null);
}

function solveAll(tasks) {
  // ---------------- PASS 1: Fast valid baseline on ALL cubes using the 6 normal views (< 0.1s total!)
  for (const task of tasks) {
    if (task.done) continue;
    for (let d1 = 0; d1 <= 10 && !task.done; d1++) {
      for (let vi = 0; vi < 6; vi++) {
        const v = task.views[vi];
        if (task.done) break;
        if (v.nextD1 !== d1) continue;
        const limit = globalW + 100000;
        const complete = searchViewLayer(task, v, d1, 10, limit, false);
        if (complete || (d1 + 10 >= task.bestLen - 1 && globalW <= limit)) {
          v.nextD1 = d1 + 1;
        }
      }
    }
    if (task.bestSol === null) {
      for (let d1 = 0; d1 <= 18 && task.bestSol === null; d1++) {
        for (let vi = 0; vi < 6; vi++) {
          const v = task.views[vi];
          if (d1 < v.h0) continue;
          searchViewLayer(task, v, d1, 22, Infinity, true);
          if (task.bestSol !== null) break;
        }
      }
    }
  }

  // ---------------- PASS 2: Unified Bayes-optimal maxD2-priority round-robin across all 54 views
  while (globalW < W_TOTAL_MAX) {
    let bestTask = null, bestView = null;
    let bestEffD2 = -1e9;
    for (const task of tasks) {
      if (task.done) continue;
      for (const v of task.views) {
        const d1 = v.nextD1;
        const maxD1ForView = v.extraLen ? 12 : MAX_D1;
        if (d1 > maxD1ForView || d1 + v.extraLen >= task.bestLen) continue;
        // Effective target d2 = bestLen - 1 - extraLen - d1
        const effD2 = (task.bestLen - 1 - v.extraLen - d1) - (task.bestLen === 15 ? 2 : 0);
        if (
          bestTask === null ||
          effD2 > bestEffD2 ||
          (effD2 === bestEffD2 && (
            d1 < bestView.nextD1 ||
            (d1 === bestView.nextD1 && (
              v.extraLen < bestView.extraLen ||
              (v.extraLen === bestView.extraLen && (
                task.bestLen > bestTask.bestLen ||
                (task.bestLen === bestTask.bestLen && (
                  v.h0 < bestView.h0 ||
                  (v.h0 === bestView.h0 && (
                    task.index < bestTask.index ||
                    (task.index === bestTask.index && v.viewIdx < bestView.viewIdx)
                  ))
                ))
              ))
            ))
          ))
        ) {
          bestEffD2 = effD2;
          bestTask = task;
          bestView = v;
        }
      }
    }
    if (bestTask === null) break;
    const d1 = bestView.nextD1;
    const sliceCap = d1 >= 14 ? Math.min(W_TOTAL_MAX, globalW + 1500000) : W_TOTAL_MAX;
    searchViewLayer(bestTask, bestView, d1, 30, sliceCap, false);
    bestView.nextD1 = d1 + 1;
  }
}

// ---------------------------------------------------------------- I/O Main
const moveName = m => FACES[MOVE_FACE[m]] + ['', '2', "'"][m % 3];
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).sort();
const tasks = ids.map((id, idx) => createTask(idx, id, readFileSync(join(I, id, 'cube.txt'), 'utf8').trim()));
solveAll(tasks);

for (const task of tasks) {
  const sol = task.bestSol ?? [];
  mkdirSync(join(O, task.id), { recursive: true });
  writeFileSync(join(O, task.id, 'solution.txt'), sol.map(moveName).join(' ') + '\n');
}
