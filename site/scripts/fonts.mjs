// Trims the text font to the characters the page uses. The full font stays behind it for any other character.
import fs from 'node:fs';
import path from 'node:path';
import subsetFont from 'subset-font';

const cmu = path.resolve('node_modules/@fontsource/cmu-serif');
const FACES = ['500', '500-italic', '700', '700-italic'];

function ranges(list) {
  const out = [];
  for (const c of [...list].sort((a, b) => a - b)) {
    const last = out.at(-1);
    if (last && last[1] === c - 1) last[1] = c; else out.push([c, c]);
  }
  return out.map(([a, b]) => `U+${a.toString(16)}${b > a ? `-${b.toString(16)}` : ''}`).join(',');
}

export async function textFaces(text, add) {
  const used = new Set([...(text + text.toUpperCase() + ' ×–—‘’“”…')].map((c) => c.codePointAt(0)));
  for (let c = 0x20; c < 0x7f; c++) used.add(c);
  let first, css = '';
  for (const f of FACES) {
    const face = fs.readFileSync(`${cmu}/latin-${f}.css`, 'utf8');
    const file = face.match(/url\(\.\/(files\/[^)]+)\)/)[1];
    const data = fs.readFileSync(`${cmu}/${file}`);
    const have = face.match(/unicode-range:([^;]+);/)[1].split(',').flatMap((r) => {
      const [a, b = a] = r.trim().slice(2).split('-').map((x) => parseInt(x, 16));
      return Array.from({ length: b - a + 1 }, (_, i) => a + i);
    });
    const core = have.filter((c) => used.has(c)), rest = have.filter((c) => !used.has(c));
    const small = await subsetFont(data, String.fromCodePoint(...core), { targetFormat: 'woff2' });
    const make = (url, set) => face.replace(`./${file}`, url).replace(/unicode-range:[^;]+;/, `unicode-range:${ranges(set)};`);
    const url = add(path.basename(file, '.woff2'), small);
    first ||= url;
    if (rest.length) css += make(add(`${path.basename(file, '.woff2')}-rest`, data), rest);
    css += make(url, core);
  }
  return { css, first };
}
