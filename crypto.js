/* ────────────────────────────────────────────────────────────────
   MiniCrypto — 비밀번호 기반 암호화 (PBKDF2-HMAC-SHA256 + AES-256-GCM)
   페이지 폴더 안에 두는 자체 포함 모듈. 외부 요청 없음.

   · 브라우저에 crypto.subtle 이 있으면 네이티브로 계산 (빠름)
   · 없으면(비보안 컨텍스트 등) 아래 순수 JS 구현으로 같은 결과를 계산
   두 경로의 출력은 동일하며(테스트로 검증), 암호문은 서로 호환된다.
   ──────────────────────────────────────────────────────────────── */
(function (root) {
  'use strict';

  /* ---------- 바이트 유틸 ---------- */
  function concat() {
    var total = 0, i, j;
    for (i = 0; i < arguments.length; i++) total += arguments[i].length;
    var out = new Uint8Array(total), off = 0;
    for (i = 0; i < arguments.length; i++) {
      var a = arguments[i];
      for (j = 0; j < a.length; j++) out[off++] = a[j];
    }
    return out;
  }
  function xor(a, b) {
    var out = new Uint8Array(a.length);
    for (var i = 0; i < a.length; i++) out[i] = a[i] ^ b[i];
    return out;
  }
  function utf8encode(str) {
    if (typeof TextEncoder !== 'undefined') return new TextEncoder().encode(str);
    var s = unescape(encodeURIComponent(str)), out = new Uint8Array(s.length);
    for (var i = 0; i < s.length; i++) out[i] = s.charCodeAt(i);
    return out;
  }
  function utf8decode(bytes) {
    if (typeof TextDecoder !== 'undefined') return new TextDecoder().decode(bytes);
    var s = '';
    for (var i = 0; i < bytes.length; i++) s += String.fromCharCode(bytes[i]);
    return decodeURIComponent(escape(s));
  }
  function b64encode(bytes) {
    var s = '', CH = 0x8000;
    for (var i = 0; i < bytes.length; i += CH) {
      s += String.fromCharCode.apply(null, bytes.subarray(i, Math.min(i + CH, bytes.length)));
    }
    return btoa(s);
  }
  function b64decode(str) {
    var bin = atob(str), out = new Uint8Array(bin.length);
    for (var i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
    return out;
  }
  function randomBytes(n) {
    var out = new Uint8Array(n), i;
    if (typeof crypto !== 'undefined' && crypto.getRandomValues) {
      crypto.getRandomValues(out);
      return out;
    }
    for (i = 0; i < n; i++) out[i] = Math.floor(Math.random() * 256);
    return out;
  }

  /* ---------- SHA-256 ---------- */
  var K256 = new Uint32Array([
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
  ]);

  function rotr(x, n) { return ((x >>> n) | (x << (32 - n))) >>> 0; }

  function sha256(msg) {
    var H = new Uint32Array([
      0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19
    ]);
    var l = msg.length;
    var padded = new Uint8Array((((l + 9 + 63) >> 6) << 6));
    padded.set(msg);
    padded[l] = 0x80;
    var dv = new DataView(padded.buffer);
    dv.setUint32(padded.length - 8, Math.floor(l / 536870912));
    dv.setUint32(padded.length - 4, (l << 3) >>> 0);

    var W = new Uint32Array(64);
    for (var off = 0; off < padded.length; off += 64) {
      var i;
      for (i = 0; i < 16; i++) W[i] = dv.getUint32(off + i * 4);
      for (i = 16; i < 64; i++) {
        var x = W[i - 15], y = W[i - 2];
        var s0 = (rotr(x, 7) ^ rotr(x, 18) ^ (x >>> 3)) >>> 0;
        var s1 = (rotr(y, 17) ^ rotr(y, 19) ^ (y >>> 10)) >>> 0;
        W[i] = (W[i - 16] + s0 + W[i - 7] + s1) >>> 0;
      }
      var a = H[0], b = H[1], c = H[2], d = H[3], e = H[4], f = H[5], g = H[6], h = H[7];
      for (i = 0; i < 64; i++) {
        var S1 = (rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25)) >>> 0;
        var ch = ((e & f) ^ (~e & g)) >>> 0;
        var t1 = (h + S1 + ch + K256[i] + W[i]) >>> 0;
        var S0 = (rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22)) >>> 0;
        var maj = ((a & b) ^ (a & c) ^ (b & c)) >>> 0;
        var t2 = (S0 + maj) >>> 0;
        h = g; g = f; f = e; e = (d + t1) >>> 0;
        d = c; c = b; b = a; a = (t1 + t2) >>> 0;
      }
      H[0] = (H[0] + a) >>> 0; H[1] = (H[1] + b) >>> 0; H[2] = (H[2] + c) >>> 0; H[3] = (H[3] + d) >>> 0;
      H[4] = (H[4] + e) >>> 0; H[5] = (H[5] + f) >>> 0; H[6] = (H[6] + g) >>> 0; H[7] = (H[7] + h) >>> 0;
    }
    var out = new Uint8Array(32), odv = new DataView(out.buffer);
    for (var k = 0; k < 8; k++) odv.setUint32(k * 4, H[k]);
    return out;
  }

  /* ---------- HMAC-SHA256 ---------- */
  function hmac(key, msg) {
    if (key.length > 64) key = sha256(key);
    var ipad = new Uint8Array(64), opad = new Uint8Array(64);
    for (var i = 0; i < 64; i++) {
      var k = i < key.length ? key[i] : 0;
      ipad[i] = k ^ 0x36;
      opad[i] = k ^ 0x5c;
    }
    return sha256(concat(opad, sha256(concat(ipad, msg))));
  }

  /* ---------- PBKDF2-HMAC-SHA256 ---------- */
  function pbkdf2(pwBytes, salt, iterations, dkLen) {
    var want = dkLen || 32;
    var blocks = Math.ceil(want / 32);
    var out = new Uint8Array(blocks * 32);
    for (var b = 1; b <= blocks; b++) {
      var idx = new Uint8Array([(b >>> 24) & 255, (b >>> 16) & 255, (b >>> 8) & 255, b & 255]);
      var u = hmac(pwBytes, concat(salt, idx));
      var t = u.slice(0);
      for (var c = 1; c < iterations; c++) {
        u = hmac(pwBytes, u);
        for (var j = 0; j < 32; j++) t[j] ^= u[j];
      }
      out.set(t, (b - 1) * 32);
    }
    return out.subarray(0, want);
  }

  /* ---------- AES-256 (encrypt only, GCM needs only forward) ---------- */
  var SBOX = new Uint8Array([
    0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab, 0x76,
    0xca, 0x82, 0xc9, 0x7d, 0xfa, 0x59, 0x47, 0xf0, 0xad, 0xd4, 0xa2, 0xaf, 0x9c, 0xa4, 0x72, 0xc0,
    0xb7, 0xfd, 0x93, 0x26, 0x36, 0x3f, 0xf7, 0xcc, 0x34, 0xa5, 0xe5, 0xf1, 0x71, 0xd8, 0x31, 0x15,
    0x04, 0xc7, 0x23, 0xc3, 0x18, 0x96, 0x05, 0x9a, 0x07, 0x12, 0x80, 0xe2, 0xeb, 0x27, 0xb2, 0x75,
    0x09, 0x83, 0x2c, 0x1a, 0x1b, 0x6e, 0x5a, 0xa0, 0x52, 0x3b, 0xd6, 0xb3, 0x29, 0xe3, 0x2f, 0x84,
    0x53, 0xd1, 0x00, 0xed, 0x20, 0xfc, 0xb1, 0x5b, 0x6a, 0xcb, 0xbe, 0x39, 0x4a, 0x4c, 0x58, 0xcf,
    0xd0, 0xef, 0xaa, 0xfb, 0x43, 0x4d, 0x33, 0x85, 0x45, 0xf9, 0x02, 0x7f, 0x50, 0x3c, 0x9f, 0xa8,
    0x51, 0xa3, 0x40, 0x8f, 0x92, 0x9d, 0x38, 0xf5, 0xbc, 0xb6, 0xda, 0x21, 0x10, 0xff, 0xf3, 0xd2,
    0xcd, 0x0c, 0x13, 0xec, 0x5f, 0x97, 0x44, 0x17, 0xc4, 0xa7, 0x7e, 0x3d, 0x64, 0x5d, 0x19, 0x73,
    0x60, 0x81, 0x4f, 0xdc, 0x22, 0x2a, 0x90, 0x88, 0x46, 0xee, 0xb8, 0x14, 0xde, 0x5e, 0x0b, 0xdb,
    0xe0, 0x32, 0x3a, 0x0a, 0x49, 0x06, 0x24, 0x5c, 0xc2, 0xd3, 0xac, 0x62, 0x91, 0x95, 0xe4, 0x79,
    0xe7, 0xc8, 0x37, 0x6d, 0x8d, 0xd5, 0x4e, 0xa9, 0x6c, 0x56, 0xf4, 0xea, 0x65, 0x7a, 0xae, 0x08,
    0xba, 0x78, 0x25, 0x2e, 0x1c, 0xa6, 0xb4, 0xc6, 0xe8, 0xdd, 0x74, 0x1f, 0x4b, 0xbd, 0x8b, 0x8a,
    0x70, 0x3e, 0xb5, 0x66, 0x48, 0x03, 0xf6, 0x0e, 0x61, 0x35, 0x57, 0xb9, 0x86, 0xc1, 0x1d, 0x9e,
    0xe1, 0xf8, 0x98, 0x11, 0x69, 0xd9, 0x8e, 0x94, 0x9b, 0x1e, 0x87, 0xe9, 0xce, 0x55, 0x28, 0xdf,
    0x8c, 0xa1, 0x89, 0x0d, 0xbf, 0xe6, 0x42, 0x68, 0x41, 0x99, 0x2d, 0x0f, 0xb0, 0x54, 0xbb, 0x16
  ]);

  function xt(a) { return ((a << 1) ^ ((a & 0x80) ? 0x1b : 0)) & 0xff; }

  function expandKey(key) {
    var Nk = 8, Nr = 14, total = 4 * (Nr + 1);
    var w = new Uint32Array(total);
    var i;
    for (i = 0; i < Nk; i++) {
      w[i] = ((key[4 * i] << 24) | (key[4 * i + 1] << 16) | (key[4 * i + 2] << 8) | key[4 * i + 3]) >>> 0;
    }
    var rcon = 1;
    for (i = Nk; i < total; i++) {
      var t = w[i - 1];
      if (i % Nk === 0) {
        t = ((t << 8) | (t >>> 24)) >>> 0;
        t = ((SBOX[(t >>> 24) & 255] << 24) | (SBOX[(t >>> 16) & 255] << 16) |
             (SBOX[(t >>> 8) & 255] << 8) | SBOX[t & 255]) >>> 0;
        t = (t ^ (rcon << 24)) >>> 0;
        rcon = xt(rcon);
      } else if (i % Nk === 4) {
        t = ((SBOX[(t >>> 24) & 255] << 24) | (SBOX[(t >>> 16) & 255] << 16) |
             (SBOX[(t >>> 8) & 255] << 8) | SBOX[t & 255]) >>> 0;
      }
      w[i] = (w[i - Nk] ^ t) >>> 0;
    }
    return { w: w, rounds: Nr };
  }

  function addRoundKey(s, w, round) {
    for (var c = 0; c < 4; c++) {
      var k = w[round * 4 + c];
      s[4 * c] ^= (k >>> 24) & 255;
      s[4 * c + 1] ^= (k >>> 16) & 255;
      s[4 * c + 2] ^= (k >>> 8) & 255;
      s[4 * c + 3] ^= k & 255;
    }
  }
  function subBytes(s) { for (var i = 0; i < 16; i++) s[i] = SBOX[s[i]]; }
  function shiftRows(s) {
    var t = s[1]; s[1] = s[5]; s[5] = s[9]; s[9] = s[13]; s[13] = t;
    t = s[2]; s[2] = s[10]; s[10] = t; t = s[6]; s[6] = s[14]; s[14] = t;
    t = s[15]; s[15] = s[11]; s[11] = s[7]; s[7] = s[3]; s[3] = t;
  }
  function mixColumns(s) {
    for (var c = 0; c < 4; c++) {
      var i = 4 * c;
      var a0 = s[i], a1 = s[i + 1], a2 = s[i + 2], a3 = s[i + 3];
      var t = a0 ^ a1 ^ a2 ^ a3;
      s[i] = a0 ^ t ^ xt(a0 ^ a1);
      s[i + 1] = a1 ^ t ^ xt(a1 ^ a2);
      s[i + 2] = a2 ^ t ^ xt(a2 ^ a3);
      s[i + 3] = a3 ^ t ^ xt(a3 ^ a0);
    }
  }
  function encryptBlock(ks, input, out, off) {
    var s = new Uint8Array(16);
    for (var i = 0; i < 16; i++) s[i] = input[i];
    addRoundKey(s, ks.w, 0);
    for (var r = 1; r < ks.rounds; r++) {
      subBytes(s); shiftRows(s); mixColumns(s); addRoundKey(s, ks.w, r);
    }
    subBytes(s); shiftRows(s); addRoundKey(s, ks.w, ks.rounds);
    for (var j = 0; j < 16; j++) out[off + j] = s[j];
  }

  /* ---------- GCM ---------- */
  function ghashMul(x, y) {
    var z = new Uint8Array(16), v = new Uint8Array(y);
    for (var i = 0; i < 128; i++) {
      var bit = (x[i >> 3] >> (7 - (i & 7))) & 1;
      if (bit) for (var j = 0; j < 16; j++) z[j] ^= v[j];
      var lsb = v[15] & 1;
      for (var k = 15; k > 0; k--) v[k] = ((v[k] >>> 1) | ((v[k - 1] & 1) << 7)) & 0xff;
      v[0] = (v[0] >>> 1) & 0xff;
      if (lsb) v[0] ^= 0xe1;
    }
    return z;
  }

  function gcmEncrypt(keyBytes, iv, plaintext) {
    var ks = expandKey(keyBytes);
    var H = new Uint8Array(16);
    encryptBlock(ks, new Uint8Array(16), H, 0);

    var J0 = new Uint8Array(16);
    J0.set(iv.subarray(0, 12));
    J0[15] = 1;

    var ct = new Uint8Array(plaintext.length);
    var ctr = new Uint8Array(J0);
    for (var off = 0; off < plaintext.length; off += 16) {
      var c0 = (((ctr[12] << 24) | (ctr[13] << 16) | (ctr[14] << 8) | ctr[15]) >>> 0) + 1 >>> 0;
      ctr[12] = (c0 >>> 24) & 255; ctr[13] = (c0 >>> 16) & 255; ctr[14] = (c0 >>> 8) & 255; ctr[15] = c0 & 255;
      var stream = new Uint8Array(16);
      encryptBlock(ks, ctr, stream, 0);
      for (var i = 0; i < 16 && off + i < ct.length; i++) ct[off + i] = plaintext[off + i] ^ stream[i];
    }

    var S = new Uint8Array(16);
    for (var o = 0; o < ct.length; o += 16) {
      var blk = new Uint8Array(16);
      blk.set(ct.subarray(o, Math.min(o + 16, ct.length)));
      S = ghashMul(xor(S, blk), H);
    }
    var lenBlk = new Uint8Array(16);
    var ldv = new DataView(lenBlk.buffer);
    ldv.setUint32(8, Math.floor((ct.length * 8) / 4294967296));
    ldv.setUint32(12, (ct.length * 8) >>> 0);
    S = ghashMul(xor(S, lenBlk), H);

    var mask = new Uint8Array(16);
    encryptBlock(ks, J0, mask, 0);
    var tag = xor(S, mask);

    var out = new Uint8Array(ct.length + 16);
    out.set(ct);
    out.set(tag, ct.length);
    return out;
  }

  /* GCM 복호화 (2단계: CTR 스트림 생성 + 태그 검증) */
  function gcmDecrypt(keyBytes, iv, ctAndTag) {
    if (ctAndTag.length < 16) throw new Error('bad ciphertext');
    var ct = ctAndTag.subarray(0, ctAndTag.length - 16);
    var tag = ctAndTag.subarray(ctAndTag.length - 16);

    var ks = expandKey(keyBytes);
    var H = new Uint8Array(16);
    encryptBlock(ks, new Uint8Array(16), H, 0);

    var J0 = new Uint8Array(16);
    J0.set(iv.subarray(0, 12));
    J0[15] = 1;

    var S = new Uint8Array(16);
    for (var o = 0; o < ct.length; o += 16) {
      var blk = new Uint8Array(16);
      blk.set(ct.subarray(o, Math.min(o + 16, ct.length)));
      S = ghashMul(xor(S, blk), H);
    }
    var lenBlk = new Uint8Array(16);
    var ldv = new DataView(lenBlk.buffer);
    ldv.setUint32(8, Math.floor((ct.length * 8) / 4294967296));
    ldv.setUint32(12, (ct.length * 8) >>> 0);
    S = ghashMul(xor(S, lenBlk), H);
    var mask = new Uint8Array(16);
    encryptBlock(ks, J0, mask, 0);
    var expect = xor(S, mask);

    var diff = 0;
    for (var i = 0; i < 16; i++) diff |= expect[i] ^ tag[i];
    if (diff !== 0) throw new Error('auth failed');

    var pt = new Uint8Array(ct.length);
    var ctr = new Uint8Array(J0);
    for (var off2 = 0; off2 < ct.length; off2 += 16) {
      var c0 = (((ctr[12] << 24) | (ctr[13] << 16) | (ctr[14] << 8) | ctr[15]) >>> 0) + 1 >>> 0;
      ctr[12] = (c0 >>> 24) & 255; ctr[13] = (c0 >>> 16) & 255; ctr[14] = (c0 >>> 8) & 255; ctr[15] = c0 & 255;
      var stream = new Uint8Array(16);
      encryptBlock(ks, ctr, stream, 0);
      for (var j = 0; j < 16 && off2 + j < pt.length; j++) pt[off2 + j] = ct[off2 + j] ^ stream[j];
    }
    return pt;
  }

  /* ---------- 네이티브 / 폴백 ---------- */
  function hasSubtle() {
    try {
      return typeof crypto !== 'undefined' && !!crypto.subtle && typeof crypto.subtle.importKey === 'function';
    } catch (e) { return false; }
  }

  function deriveBitsFallback(pin, salt, iterations) {
    return new Promise(function (resolve) {
      setTimeout(function () { resolve(pbkdf2(utf8encode(pin), salt, iterations, 32)); }, 0);
    });
  }

  function deriveBits(pin, salt, iterations) {
    if (!hasSubtle()) return deriveBitsFallback(pin, salt, iterations);
    return crypto.subtle.importKey('raw', utf8encode(pin), 'PBKDF2', false, ['deriveBits'])
      .then(function (base) {
        return crypto.subtle.deriveBits(
          { name: 'PBKDF2', salt: salt, iterations: iterations, hash: 'SHA-256' }, base, 256
        );
      })
      .then(function (bits) { return new Uint8Array(bits); })
      .catch(function () { return deriveBitsFallback(pin, salt, iterations); });
  }

  function encrypt(keyBytes, iv, plaintextBytes) {
    if (hasSubtle()) {
      return crypto.subtle.importKey('raw', keyBytes, 'AES-GCM', false, ['encrypt'])
        .then(function (k) {
          return crypto.subtle.encrypt({ name: 'AES-GCM', iv: iv, tagLength: 128 }, k, plaintextBytes);
        })
        .then(function (buf) { return new Uint8Array(buf); })
        .catch(function () { return gcmEncrypt(keyBytes, iv, plaintextBytes); });
    }
    return new Promise(function (resolve) { setTimeout(function () { resolve(gcmEncrypt(keyBytes, iv, plaintextBytes)); }, 0); });
  }

  function decrypt(keyBytes, iv, ctAndTag) {
    if (hasSubtle()) {
      return crypto.subtle.importKey('raw', keyBytes, 'AES-GCM', false, ['decrypt'])
        .then(function (k) {
          return crypto.subtle.decrypt({ name: 'AES-GCM', iv: iv, tagLength: 128 }, k, ctAndTag);
        })
        .then(function (buf) { return new Uint8Array(buf); })
        .catch(function (err) { throw err; });
    }
    return new Promise(function (resolve, reject) {
      setTimeout(function () {
        try { resolve(gcmDecrypt(keyBytes, iv, ctAndTag)); } catch (e) { reject(e); }
      }, 0);
    });
  }

  /* ---------- 묶음(bundle) ---------- */
  function pack(dataObj, pin, iterations) {
    var iter = iterations || 120000;
    var salt = randomBytes(16);
    var iv = randomBytes(12);
    var plain = utf8encode(JSON.stringify(dataObj));
    return deriveBits(pin, salt, iter).then(function (key) {
      return encrypt(key, iv, plain).then(function (ct) {
        var bundle = { v: 1, i: iter, s: b64encode(salt), n: b64encode(iv), c: b64encode(ct) };
        return b64encode(utf8encode(JSON.stringify(bundle)));
      });
    });
  }

  function unpack(bundleB64, pin) {
    var bundle;
    try {
      bundle = JSON.parse(utf8decode(b64decode(bundleB64)));
    } catch (e) {
      return Promise.reject(new Error('bad bundle'));
    }
    var salt = b64decode(bundle.s), iv = b64decode(bundle.n), ct = b64decode(bundle.c);
    return deriveBits(pin, salt, bundle.i).then(function (key) {
      return decrypt(key, iv, ct).then(function (plain) {
        return { data: JSON.parse(utf8decode(plain)), key: key, bundle: bundle };
      });
    });
  }

  /* 재저장: 같은 salt·키로 새 IV 로 암호화 */
  function reseal(bundleB64, key, dataObj) {
    var bundle = JSON.parse(utf8decode(b64decode(bundleB64)));
    var iv = randomBytes(12);
    var plain = utf8encode(JSON.stringify(dataObj));
    return encrypt(key, iv, plain).then(function (ct) {
      var next = { v: 1, i: bundle.i, s: bundle.s, n: b64encode(iv), c: b64encode(ct) };
      return b64encode(utf8encode(JSON.stringify(next)));
    });
  }

  root.MiniCrypto = {
    sha256: sha256,
    hmac: hmac,
    pbkdf2: pbkdf2,
    gcmEncrypt: gcmEncrypt,
    gcmDecrypt: gcmDecrypt,
    b64encode: b64encode,
    b64decode: b64decode,
    utf8encode: utf8encode,
    utf8decode: utf8decode,
    randomBytes: randomBytes,
    deriveBits: deriveBits,
    pack: pack,
    unpack: unpack,
    reseal: reseal
  };
})(typeof globalThis !== 'undefined' ? globalThis : window);
