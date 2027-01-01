// Sets characters that pdflatex lacks, such as Chinese and Cyrillic, with XeLaTeX and fonts of the system.
// A character that no font has is printed as its code point, so that no script stops the build.
import { execFile, execFileSync } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';

const ranges = (s) => s.trim().split(/\s+/).map((r) => { const [a, b = a] = r.split('-').map((x) => parseInt(x, 16)); return [a, b]; });
const within = (rs, c) => {
  let lo = 0, hi = rs.length - 1;
  while (lo <= hi) {
    const m = (lo + hi) >> 1;
    if (c < rs[m][0]) hi = m - 1; else if (c > rs[m][1]) lo = m + 1; else return true;
  }
  return false;
};
// What pdflatex sets in the T1 encoding, and which of those XeLaTeX's Latin Modern lacks.
const KNOWN = ranges('a0-125 128-137 139-13e 141-148 14a-165 168-17e 192 1c4-1d4 1e2-1e3 1e6-1eb 1f0 1f4-1f5 218-21b 232-233 237 2c6-2c7 2d8-2d9 2db-2dd e3f 1e02-1e03 1e0d 1e1e-1e21 1e25 1e30-1e31 1e37 1e43 1e45 1e47 1e5b 1e63 1e6d 1e8e-1e91 1e9e 1ef2-1ef3 200c 2010-2016 2018-201a 201c-201e 2020-2022 2026 2030-2031 2039-203b 203d 2044 204e 2052 20a1 20a4 20a6 20a9 20ab-20ac 20b1 2103 2116-2117 211e 2120 2122 2126-2127 212e 2190-2193 2329-232a 2422-2423 25e6 25ef 266a 27e8-27e9');
const LACKS = ranges('1c4-1cc 1e2-1e3 1e8-1e9 232-233 1e02-1e03 1e1e-1e21 1e30-1e31 1e8e-1e91 1e9e 200c 2012 2015 204e 25ef 27e8-27e9 fb05-fb06');
const OTHER = /[^\x00-\x7f]/u;
const known = (c) => within(KNOWN, c.codePointAt(0));

// Control characters and invisible marks that carry nothing on paper.
export const clean = (s) => s.replace(/[\x00-\x08\x0b\x0c\x0e-\x1f\x7f-\x9f\u00ad\u200b\u200e\u200f\u202a-\u202e\u2060-\u206f\ufe00-\ufe0f\ufeff\ufff9-\ufffc\u{1f3fb}-\u{1f3ff}\u{e0000}-\u{e01ef}]/gu, '')
  .replace(/[\ufb00-\ufb06]/g, (c) => c.normalize('NFKC')).replace(/[\u2000-\u200a\u2028\u2029\u202f\u205f]/g, ' ').replace(/\p{Cs}/gu, '\ufffd');

/** Whether the LaTeX source needs more than pdflatex. */
export const foreign = (s) => OTHER.test(s) && [...new Set(s.match(/[^\x00-\x7f]/gu))].some((c) => !known(c));

const apt = (...a) => new Promise((ok) => execFile('sudo', ['apt-get', ...a], { timeout: 600000, maxBuffer: 1 << 26, env: { ...process.env, DEBIAN_FRONTEND: 'noninteractive' } }, (err, _, e) => {
  if (err) console.warn(`warning: could not install fonts for other scripts: ${String(e || err.message).slice(-300)}`);
  ok(!err);
}));

const PREFER = [/^Noto Serif$/, /^Noto Serif /, /^Noto Naskh Arabic$/, /^Noto Sans$/, /^Noto Sans (?!Symbols|Math)/, /CJK|WenQuanYi Micro Hei$|Droid Sans Fallback|Hiragino|PingFang|Heiti|Songti/, /^DejaVu Serif$/, /^DejaVu Sans$/, /Math|Symbols/, /^Noto/];
const rank = (f) => { const i = PREFER.findIndex((r) => r.test(f.family)); return i < 0 ? PREFER.length : i; };

function installed() {
  let out = '';
  try { out = execFileSync('fc-list', ['--format', '%{file}\t%{index}\t%{family[0]}\t%{style[0]}\t%{charset}\n'], { encoding: 'utf8', maxBuffer: 1 << 28 }); } catch { return []; }
  return out.split('\n').map((l) => l.split('\t'))
    .filter(([file, index, family, style, set]) => set && /\.(?:ttf|otf|ttc|otc)$/i.test(file) && !/["\\{}%#\[\]:^~$&]/.test(file) && !/color|emoji|lastresort|mono/i.test(`${file} ${family}`) && +index < 65536)
    .map(([file, index, family, style, set]) => ({ file, index: +index, family, odd: /^(?:10 )?(?:Regular|Book|Roman|Normal)$/i.test(style) ? 0 : 1, set: ranges(set) }))
    .sort((a, b) => a.odd - b.odd || rank(a) - rank(b) || a.file.localeCompare(b.file));
}

let ready;
/** { engine, fonts } for sources with other scripts. GitHub's runners get what they lack. */
export function others(pdf) {
  return (ready ||= (async () => {
    const xe = path.join(path.dirname(pdf), path.basename(pdf).replace('pdflatex', 'xelatex'));
    const has = (f) => fs.existsSync(f);
    if (process.env.GITHUB_ACTIONS) {
      const want = [!has(xe) && 'texlive-xetex', !has('/usr/share/fonts/truetype/noto/NotoSerif-Regular.ttf') && 'fonts-noto-core', !has('/usr/share/fonts/truetype/wqy/wqy-microhei.ttc') && 'fonts-wqy-microhei'].filter(Boolean);
      if (want.length) { await apt('update', '-q'); await apt('install', '-y', '-q', '--no-install-recommends', ...want); }
    }
    return has(xe) ? { engine: xe, fonts: installed() } : { engine: '', fonts: [] };
  })());
}

const RTL = /[\u0590-\u08ff\ufb1d-\ufdff\ufe70-\ufefe\u{10800}-\u{10fff}\u{1e800}-\u{1efff}]/u;
const CJK = /[\u2e80-\u9fff\uf900-\ufaff\uff00-\uffef\u{20000}-\u{3ffff}]/u;
const SHAPE = [[/[\u0600-\u08ff\ufb50-\ufdff\ufe70-\ufefe]/, 'arab'], [/[\u0900-\u097f]/, 'dev2'], [/[\u0980-\u09ff]/, 'bng2'], [/[\u0a00-\u0a7f]/, 'gur2'], [/[\u0a80-\u0aff]/, 'gjr2'], [/[\u0b00-\u0b7f]/, 'ory2'],
  [/[\u0b80-\u0bff]/, 'tml2'], [/[\u0c00-\u0c7f]/, 'tel2'], [/[\u0c80-\u0cff]/, 'knd2'], [/[\u0d00-\u0d7f]/, 'mlm2'], [/[\u0d80-\u0dff]/, 'sinh'], [/[\u0e00-\u0e7f]/, 'thai'], [/[\u0e80-\u0eff]/, 'lao '],
  [/[\u0f00-\u0fff]/, 'tibt'], [/[\u1000-\u109f]/, 'mym2'], [/[\u1780-\u17ff]/, 'khmr'], [/[\u0590-\u05ff]/, 'hebr']];
const code = (c) => `\\texttt{[U+${c.codePointAt(0).toString(16).toUpperCase().padStart(4, '0')}]}`;
const MACROS = '\\makeatletter\n\\DeclareRobustCommand\\otherfont@[2]{\\relax\\ifmmode\\mathord{\\text{\\otherfont@{#1}{#2}}}\\else{\\font\\otherface="#1" at \\f@size pt \\otherface #2}\\fi}\n'
  + '\\protected\\def\\otherfont#1#2{\\ifdefined\\texorpdfstring\\texorpdfstring{\\otherfont@{#1}{#2}}{#2}\\else\\otherfont@{#1}{#2}\\fi}\n'
  + '\\protected\\def\\rightward#1{\\ifdefined\\texorpdfstring\\texorpdfstring{\\beginR#1\\endR}{#1}\\else\\beginR#1\\endR\\fi}\n\\TeXXeTstate=1\n\\makeatother\n';

/**
 * The source with every character its engine lacks set in another font. Without `kit.engine` the source stays
 * for pdflatex and such characters become code points. `lost` collects the characters no font has.
 */
export function dress(src, kit, lost = new Set()) {
  if (!OTHER.test(src)) return src;
  const xe = Boolean(kit.engine);
  const plainChar = (c) => c < '\x80' || known(c) && !kit.lacks?.has(c) && !(xe && within(LACKS, c.codePointAt(0)));
  const faces = new Map(), found = new Map();
  const face = (c, near) => {
    const k = c.codePointAt(0);
    if (near && within(near.set, k)) return near;
    if (!found.has(k)) found.set(k, kit.fonts.find((f) => within(f.set, k)) || null);
    return found.get(k);
  };
  const name = (f, c) => {
    const shape = SHAPE.find(([r]) => r.test(c))?.[1];
    const spec = `[${f.file}]${f.index ? `(${f.index})` : ''}${shape ? `:script=${shape}` : ''}`;
    if (!faces.has(spec)) faces.set(spec, `\\otherface${[...faces.size.toString(26)].map((d) => String.fromCharCode(65 + parseInt(d, 26))).join('')}`);
    return faces.get(spec);
  };
  const run = (s) => {
    let out = '', cur = null, buf = '';
    const flush = () => { if (buf) out += `\\otherfont{${name(cur, buf)}}{${buf}}`; buf = ''; };
    for (const c of s) {
      if (/[\u200c\u200d]/.test(c)) { if (buf) buf += c; continue; }
      const f = face(c, cur);
      if (!f) { flush(); lost.add(c); out += code(c); continue; }
      if (f !== cur) { flush(); cur = f; }
      buf += c;
      // Lines may break between the characters of Chinese and Japanese.
      if (CJK.test(c)) { flush(); out += '\\allowbreak{}'; }
    }
    flush();
    return out;
  };
  const odd = (c) => !plainChar(c) || xe && /[\u200c\u200d]/.test(c);
  const body = src.replace(/[^\x00-\x7f]+(?: [^\x00-\x7f]+)*/gu, (all) => {
    const words = all.split(' ');
    let out = '';
    for (let i = 0; i < words.length; i++) {
      if (i) out += ' ';
      if (xe && RTL.test(words[i]) && [...words[i]].every(odd)) {
        const g = [run(words[i])];
        while (i + 1 < words.length && RTL.test(words[i + 1]) && [...words[i + 1]].every(odd)) g.push(run(words[++i]));
        out += `\\rightward{${g.join(' ')}}`;
        continue;
      }
      let buf = '';
      const cs = [...words[i]];
      cs.forEach((c, q) => {
        if (odd(c) || xe && cs[q + 1] && /\p{M}/u.test(cs[q + 1]) && odd(cs[q + 1])) buf += c;
        else { out += (buf && run(buf)) + c; buf = ''; }
      });
      if (buf) out += run(buf);
    }
    return out;
  });
  if (!xe) return body;
  const decl = [...faces].map(([spec, n]) => `\\protected\\def${n}{${spec}}`).join('');
  return body.replace('\\usepackage[T1]{fontenc}\n\\usepackage{lmodern}\n', '').replace(/^\\(?:usepackage\[hidelinks\]|begin\{document\})/m, (at) => `${MACROS}${decl}\n${at}`);
}
