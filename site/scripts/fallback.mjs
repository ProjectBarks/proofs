// Writes gallery entries for proofs that have none of their own, using the gallery's own compiler to keep
// only what it can draw. Run inside the staged gallery: node scripts/fallback.mjs fallback.json
import fs from 'node:fs';
import { createRequire } from 'node:module';
import path from 'node:path';
import { compileEntry } from './compile.mjs';

const katex = createRequire(path.resolve('package.json'))('katex');
const draws = (m, displayMode) => {
  try { katex.renderToString(m, { displayMode, throwOnError: true, strict: 'ignore' }); return true; } catch { return false; }
};
const code = (m) => '`' + m.replace(/[`$\n]+/g, ' ').trim() + '`';
const bare = (s) => s.replace(/\$|&(dollar|#0*36|#x0*24);/gi, '').replace(/MATHX/g, 'MATH X').replace(/\]\(/g, '] (');

// Math the gallery cannot draw stays as code; links it refuses become text.
function tame(s) {
  const held = [];
  const hold = (v) => `\u0001${held.push(v) - 1}\u0001`;
  s = s.replace(/\\\[([\s\S]+?)\\\]/g, '$$$$$1$$$$').replace(/\\\(([\s\S]+?)\\\)/g, '$$$1$$');
  s = s.replace(/\$\$([\s\S]+?)\$\$/g, (_, m) => hold(draws(m.trim(), true) ? `\n\n$$${m.trim()}$$\n\n` : code(m)));
  s = s.replace(/\$([^$\n](?:[^$]*?[^$\n\\])?)\$/g, (all, m) => hold(draws(m, false) ? all : code(m)));
  s = s.replace(/\$/g, '').replace(/!?\[([^\]\n]*)\]\((?!https?:)[^)\n]*\)/g, '$1').replace(/\]\(/g, (all, at) => (/^\]\(https?:/.test(s.slice(at, at + 10)) ? all : '] ('));
  s = s.replace(/^\s{0,3}\[[^\]\n]+\]:\s*\S+.*$/gm, '');
  return s.replace(/\u0001(\d+)\u0001/g, (_, i) => held[i]);
}
const line = (s) => s.replace(/\$\$([\s\S]+?)\$\$/g, (_, m) => `$${m.trim()}$`).replace(/\s+/g, ' ').trim();

function write(e, fix) {
  const meta = { title: e.title, status: e.status, importance: e.importance, source: fix(line(e.source)), checked: fix(line(e.checked)) };
  if (e.priority) meta.priority = fix(line(e.priority));
  if (e.topic) meta.topic = e.topic;
  const body = [fix(e.summary)];
  if (e.background) body.push(`## Background\n\n${fix(e.background)}`);
  if (e.question) body.push(`## Question\n\n${fix(e.question)}`);
  if (e.status !== 'previously-solved' || e.proof) {
    body.push(`## Proof\n\n### Theorem\n\n${fix(e.claim)}${e.proof ? `\n\n#### Proof\n\n${fix(e.proof)}` : ''}`);
  }
  const file = `proofs/${e.id}.md`;
  fs.writeFileSync(file, `---\n${Object.entries(meta).map(([k, v]) => `${k}: ${JSON.stringify(v)}`).join('\n')}\n---\n\n${body.join('\n\n')}\n`);
  const { entry: c } = compileEntry(file);
  const text = [c.background, c.question, c.statement, c.body].join(' ').replace(/<annotation[\s\S]*?<\/annotation>/g, '').replace(/<[^>]+>/g, '');
  if (/\$|MATHX\d/.test(text)) throw new Error(`${file}: unrendered math`);
}

for (const e of JSON.parse(fs.readFileSync(process.argv[2], 'utf8'))) {
  const tries = [[e, tame], [{ ...e, proof: '' }, tame], [{ ...e, proof: '', background: '', question: '' }, bare]];
  for (const [i, [v, fix]] of tries.entries()) {
    try { write(v, fix); break; } catch (err) {
      if (i === tries.length - 1) throw err;
      console.warn(`${e.id}: showing less of it (${err.message.slice(0, 160)})`);
    }
  }
}
