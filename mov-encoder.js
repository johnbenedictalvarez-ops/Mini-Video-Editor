/* QuickTime Animation (qtrle, 32-bit ARGB with alpha) encoder + .mov writer.
   Same codec and stream layout as ffmpeg's qtrle encoder: a keyframe every second,
   delta frames that only rewrite changed rows, 7-byte packets for unchanged frames. */
(function (global) {
  'use strict';

  function Bytes(cap) { this.b = new Uint8Array(cap || 65536); this.n = 0; }
  Bytes.prototype.need = function (k) {
    if (this.n + k > this.b.length) { const nb = new Uint8Array(Math.max(this.b.length * 2, this.n + k)); nb.set(this.b.subarray(0, this.n)); this.b = nb; }
  };
  Bytes.prototype.u8 = function (v) { this.need(1); this.b[this.n++] = v & 255; };
  Bytes.prototype.u16 = function (v) { this.need(2); this.b[this.n++] = (v >>> 8) & 255; this.b[this.n++] = v & 255; };
  Bytes.prototype.u32 = function (v) { this.need(4); const b = this.b; let n = this.n; b[n++] = (v >>> 24) & 255; b[n++] = (v >>> 16) & 255; b[n++] = (v >>> 8) & 255; b[n++] = v & 255; this.n = n; };
  Bytes.prototype.argb = function (px, i) { this.need(4); const b = this.b, o = i * 4; let n = this.n; b[n++] = px[o + 3]; b[n++] = px[o]; b[n++] = px[o + 1]; b[n++] = px[o + 2]; this.n = n; };
  Bytes.prototype.str = function (s) { for (let i = 0; i < s.length; i++) this.u8(s.charCodeAt(i)); };
  Bytes.prototype.out = function () { return this.b.slice(0, this.n); };

  // pixels [from, to) of one row: runs of 2+ equal pixels as repeat codes, the rest as literals
  function segment(out, px, u32, base, from, to) {
    let i = from;
    while (i < to) {
      const v = u32[base + i]; let j = i + 1;
      while (j < to && j - i < 127 && u32[base + j] === v) j++;
      if (j - i >= 2) { out.u8(-(j - i)); out.argb(px, base + i); i = j; continue; }
      let k = i + 1;
      while (k < to && k - i < 127 && !(k + 1 < to && u32[base + k] === u32[base + k + 1])) k++;
      out.u8(k - i); for (let p = i; p < k; p++) out.argb(px, base + p);
      i = k;
    }
  }
  function skip(out, n, first) { // first skip is a bare byte, later ones follow a 0 code
    let a = Math.min(n, 254);
    if (first) { out.u8(a + 1); n -= a; }
    while (n > 0) { a = Math.min(n, 254); out.u8(0); out.u8(a + 1); n -= a; }
  }

  function QtrleWriter(width, height, fps) {
    this.w = width; this.h = height; this.fps = fps;
    const ntsc = [23.976, 29.97, 59.94].some(f => Math.abs(f - fps) < 0.01);
    this.ts = ntsc ? Math.round(fps * 1.001) * 1000 : Math.round(fps * 1000);
    this.delta = ntsc ? 1001 : 1000;
    this.gop = Math.max(1, Math.round(fps));
    this.packets = []; this.sizes = []; this.keys = [];
    this.prev = null; this.prev32 = null; this.cur = null; this.cur32 = null;
  }
  // rgba: Uint8ClampedArray of the new frame, or null when the frame is identical to the last one
  QtrleWriter.prototype.addFrame = function (rgba) {
    const i = this.sizes.length, key = i % this.gop === 0;
    if (rgba) { this.prev = this.cur; this.prev32 = this.cur32; this.cur = rgba; this.cur32 = new Uint32Array(rgba.buffer, rgba.byteOffset, rgba.length >> 2); }
    if (!this.cur) throw new Error('first frame needs pixels');
    let pkt;
    if (key) pkt = this.keyframe();
    else if (!rgba || !this.prev) pkt = this.same();
    else pkt = this.diff();
    if (key) this.keys.push(i + 1);
    this.packets.push(pkt); this.sizes.push(pkt.length);
    if (rgba) { this.prev = null; this.prev32 = null; }
  };
  QtrleWriter.prototype.same = function () { const o = new Bytes(8); o.u32(7); o.u16(0); o.u8(0); return o.out(); };
  QtrleWriter.prototype.keyframe = function () {
    const W = this.w, H = this.h, px = this.cur, u32 = this.cur32, o = new Bytes(W * H / 4 + 1024);
    o.u32(0); o.u16(0);
    for (let y = 0; y < H; y++) { o.u8(1); segment(o, px, u32, y * W, 0, W); o.u8(0xFF); }
    o.u8(0);
    const r = o.out(); new DataView(r.buffer).setUint32(0, r.length); return r;
  };
  QtrleWriter.prototype.diff = function () {
    const W = this.w, H = this.h, a = this.cur32, b = this.prev32, px = this.cur;
    const rowDiff = y => { const s = y * W, e = s + W; for (let k = s; k < e; k++) if (a[k] !== b[k]) return true; return false; };
    let y0 = 0; while (y0 < H && !rowDiff(y0)) y0++;
    if (y0 === H) return this.same();
    let y1 = H - 1; while (y1 > y0 && !rowDiff(y1)) y1--;
    const o = new Bytes(65536);
    o.u32(0); o.u16(8); o.u16(y0); o.u16(0); o.u16(y1 - y0 + 1); o.u16(0);
    for (let y = y0; y <= y1; y++) {
      const base = y * W; let x = 0, first = true;
      while (x < W) {
        let s = x; while (s < W && a[base + s] === b[base + s]) s++;
        if (s === W) break;
        skip(o, s - x, first); first = false;
        let e = s + 1; // changed span ends at 3+ unchanged pixels in a row
        while (e < W) {
          if (a[base + e] !== b[base + e]) { e++; continue; }
          let q = e; while (q < W && q - e < 3 && a[base + q] === b[base + q]) q++;
          if (q - e >= 3 || q === W) break;
          e = q;
        }
        segment(o, px, a, base, s, e); x = e;
      }
      if (first) o.u8(1);
      o.u8(0xFF);
    }
    o.u8(0);
    const r = o.out(); new DataView(r.buffer).setUint32(0, r.length); return r;
  };

  // ---------- QuickTime container ----------
  function atom(type, ...parts) {
    const body = parts.flat().filter(Boolean), len = 8 + body.reduce((s, p) => s + p.length, 0);
    const o = new Bytes(len); o.u32(len); o.str(type); body.forEach(p => { o.need(p.length); o.b.set(p, o.n); o.n += p.length; }); return o.out();
  }
  const raw = fn => { const o = new Bytes(256); fn(o); return o.out(); };
  const matrix = o => [0x10000, 0, 0, 0, 0x10000, 0, 0, 0, 0x40000000].forEach(v => o.u32(v));

  QtrleWriter.prototype.finish = function () {
    const W = this.w, H = this.h, N = this.sizes.length, ts = this.ts;
    const mediaDur = N * this.delta, movieDur = Math.round(mediaDur * 1000 / ts);
    const ftyp = raw(o => { o.u32(20); o.str('ftyp'); o.str('qt  '); o.u32(0x200); o.str('qt  '); });
    const data = this.sizes.reduce((s, v) => s + v, 0), big = 16 + data > 0xFFFFFFFF;
    const mdatHead = raw(o => { if (big) { o.u32(1); o.str('mdat'); const t = 16 + data; o.u32(Math.floor(t / 4294967296)); o.u32(t >>> 0); } else { o.u32(8 + data); o.str('mdat'); } });
    let off = ftyp.length + mdatHead.length; const offs = [];
    for (const s of this.sizes) { offs.push(off); off += s; }
    const co64 = off > 0xFFFFFFFF;

    const mvhd = atom('mvhd', raw(o => { o.u32(0); o.u32(0); o.u32(0); o.u32(1000); o.u32(movieDur); o.u32(0x10000); o.u16(0x100); for (let i = 0; i < 10; i++) o.u8(0); matrix(o); for (let i = 0; i < 6; i++) o.u32(0); o.u32(2); }));
    const tkhd = atom('tkhd', raw(o => { o.u32(3); o.u32(0); o.u32(0); o.u32(1); o.u32(0); o.u32(movieDur); o.u32(0); o.u32(0); o.u16(0); o.u16(0); o.u16(0); o.u16(0); matrix(o); o.u32(W * 65536); o.u32(H * 65536); }));
    const edts = atom('edts', atom('elst', raw(o => { o.u32(0); o.u32(1); o.u32(movieDur); o.u32(0); o.u32(0x10000); })));
    const mdhd = atom('mdhd', raw(o => { o.u32(0); o.u32(0); o.u32(0); o.u32(ts); o.u32(mediaDur); o.u16(0x7FFF); o.u16(0); }));
    const hdlr1 = atom('hdlr', raw(o => { o.u32(0); o.str('mhlr'); o.str('vide'); o.u32(0); o.u32(0); o.u32(0); o.u8(12); o.str('VideoHandler'); }));
    const vmhd = atom('vmhd', raw(o => { o.u32(1); o.u16(0); o.u16(0); o.u16(0); o.u16(0); }));
    const hdlr2 = atom('hdlr', raw(o => { o.u32(0); o.str('dhlr'); o.str('url '); o.u32(0); o.u32(0); o.u32(0); o.u8(11); o.str('DataHandler'); }));
    const dinf = atom('dinf', atom('dref', raw(o => { o.u32(0); o.u32(1); }), atom('url ', raw(o => o.u32(1)))));
    const entry = atom('rle ', raw(o => {
      for (let i = 0; i < 6; i++) o.u8(0); o.u16(1); o.u16(0); o.u16(0); o.str('FFMP'); o.u32(0x200); o.u32(0x200);
      o.u16(W); o.u16(H); o.u32(0x480000); o.u32(0x480000); o.u32(0); o.u16(1);
      const name = 'Animation'; o.u8(name.length); o.str(name); for (let i = name.length; i < 31; i++) o.u8(0);
      o.u16(32); o.u16(0xFFFF);
    }), atom('fiel', raw(o => { o.u8(1); o.u8(0); })), atom('pasp', raw(o => { o.u32(1); o.u32(1); })));
    const stsd = atom('stsd', raw(o => { o.u32(0); o.u32(1); }), entry);
    const stts = atom('stts', raw(o => { o.u32(0); o.u32(1); o.u32(N); o.u32(this.delta); }));
    const stss = atom('stss', raw(o => { o.u32(0); o.u32(this.keys.length); this.keys.forEach(k => o.u32(k)); }));
    const stsc = atom('stsc', raw(o => { o.u32(0); o.u32(1); o.u32(1); o.u32(1); o.u32(1); }));
    const stsz = atom('stsz', raw(o => { o.u32(0); o.u32(0); o.u32(N); this.sizes.forEach(s => o.u32(s)); }));
    const stco = co64
      ? atom('co64', raw(o => { o.u32(0); o.u32(N); offs.forEach(v => { o.u32(Math.floor(v / 4294967296)); o.u32(v >>> 0); }); }))
      : atom('stco', raw(o => { o.u32(0); o.u32(N); offs.forEach(v => o.u32(v)); }));
    const moov = atom('moov', mvhd, atom('trak', tkhd, edts, atom('mdia', mdhd, hdlr1, atom('minf', vmhd, hdlr2, dinf, atom('stbl', stsd, stts, stss, stsc, stsz, stco)))));
    return new Blob([ftyp, mdatHead, ...this.packets, moov], {type: 'video/quicktime'});
  };

  global.QtrleWriter = QtrleWriter;
})(typeof window !== 'undefined' ? window : globalThis);
