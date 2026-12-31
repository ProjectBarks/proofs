// The record of how an entry was checked: checks/<id>.json. checks/_earlier.json lists entries made before records were required.
import fs from 'node:fs';
import path from 'node:path';

const esc = (s) => String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
const read = (f) => (fs.existsSync(f) ? JSON.parse(fs.readFileSync(f, 'utf8')) : null);
const folder = (dir) => path.resolve(dir, '..', 'checks');

// An entry added since the rule stays off the page until its record passes.
export const withheld = (dir, id) => {
  const earlier = read(path.join(folder(dir), '_earlier.json'));
  return Boolean(earlier) && !earlier.includes(id) && read(path.join(folder(dir), `${id}.json`))?.verdict !== 'pass';
};

export function loadChecks(file, id, r) {
  const c = read(path.join(folder(path.dirname(file)), `${id}.json`));
  if (!c) return null;
  const errors = [];
  const t = (s) => { try { return r.inline(s); } catch (e) { errors.push(e.message); return esc(s); } };
  const cited = (l = []) => l.map((s) => ({ cite: t(s.cite), note: t(s.note) }));
  return {
    label: esc(c.label), human: Boolean(c.human), reviewer: c.reviewer ? esc(c.reviewer) : '',
    questions: c.questions.map((q) => ({ quote: t(q.quote.replace(/^["“]|["”]$/g, '')), where: t(q.where) })),
    statements: c.statements.map((s) => ({ statement: t(s.statement), how: t(s.how), lean: Boolean(s.lean) })),
    read: (c.sources_read || []).map(t), missing: cited(c.key_unread), minor: cited(c.minor_unread),
    repaired: c.repaired ? t(c.repaired) : '', hold: c.hold ? esc(c.hold) : '',
    gaps: c.verdict === 'pass' ? [] : (c.gaps?.length ? c.gaps : ['Its checks are incomplete.']).map(t),
    errors,
  };
}

const uniq = (l, k = (x) => x) => [...new Map(l.map((x) => [k(x), x])).values()];

// A combined entry shows the records of its parts together.
export function joinChecks(sections) {
  const cs = sections.map((s) => s.member.checks);
  if (!cs.some(Boolean)) return null;
  const got = cs.filter(Boolean), all = (k) => got.flatMap((c) => c[k]);
  const human = cs.every((c) => c?.human);
  const labels = uniq(got.map((c) => c.label));
  return {
    label: labels.length === 1 ? labels[0] : human ? labels.join('; ') : got.find((c) => !c.human).label,
    human, reviewer: human ? uniq(got.map((c) => c.reviewer)).join('; ') : '',
    questions: uniq(all('questions'), (q) => q.quote),
    groups: sections.map((s, i) => ({ n: i + 1, id: s.of, label: s.label, statements: s.member.checks?.statements || [] })).filter((g) => g.statements.length),
    read: uniq(all('read')), missing: uniq(all('missing'), (s) => s.cite), minor: uniq(all('minor'), (s) => s.cite),
    repaired: got.map((c) => c.repaired).filter(Boolean).join(' '), hold: got.find((c) => c.hold)?.hold || '',
    gaps: uniq([...all('gaps'), ...(cs.every(Boolean) ? [] : ['The checks of one part are not recorded yet.'])]),
    errors: [],
  };
}

const list = (l) => `<ul>${l.map((x) => `<li>${x}</li>`).join('')}</ul>`;
const cited = (s) => `${s.cite}<span class="why">${s.note}</span>`;

// Neighbouring statements checked the same way share one cell.
const rows = (l) => l.map((s, i) => {
  let n = 1;
  while (l[i + n]?.how === s.how) n++;
  const again = i && l[i - 1].how === s.how;
  return `<tr><td>${s.statement}</td><td class="${s.lean ? 'in-lean' : 'off-lean'}${again ? ' again' : ''}"${!again && n > 1 ? ` rowspan="${n}"` : ''}>${s.how}</td></tr>`;
}).join('');
const COLS = '<colgroup><col class="wide"><col></colgroup>';
const asked = (l, first) => (l.length ? `<tbody class="asked">${l.map((q, i) => `<tr><td colspan="2">${first && !i ? `<span class="cap">Original question${l.length > 1 || first > 1 ? 's' : ''}</span>` : ''}<q>${q.quote}</q><span class="why">${q.where}</span></td></tr>`).join('')}</tbody>` : '');
const group = (g, l = g.statements) => (l.length ? `<tbody>${g.id ? `<tr class="of-part"><th colspan="2" scope="rowgroup"><b>${g.n}</b><a href="#${g.id}">${g.label}</a></th></tr>` : ''}${rows(l)}</tbody>` : '');
const count = (n, one) => (n ? `${n} more ${one}${n === 1 ? '' : 's'}` : '');

export function checksMarkup(c) {
  if (!c) return '';
  const note = (k, v) => (v ? `<p class="note"><b>${k}</b> ${v}</p>` : '');
  const groups = c.groups || [{ statements: c.statements }];
  const total = groups.reduce((n, g) => n + g.statements.length, 0);
  // A long table opens on its first rows; the rest unfolds below it.
  const keep = total <= 4 ? total : c.groups ? 2 : 3;
  const qs = c.questions.length > 2 ? c.questions.slice(0, 1) : c.questions, rest = c.questions.slice(qs.length);
  const hidden = groups.reduce((n, g) => n + Math.max(0, g.statements.length - keep), 0);
  const fold = (label, body, cls) => (label ? `<details class="rest ${cls}"><summary>${label}</summary><table>${COLS}${body}</table></details>` : '');
  return `<section class="checks" aria-label="What was proved and how it was checked">`
    + `<p class="by${c.human ? ' human' : ''}"><span>Checked by</span> <b>${c.label}</b>${c.reviewer ? ` (${c.reviewer})` : ''}</p>`
    + (c.hold ? `<p class="note hold">${c.hold}</p>` : '')
    + (c.gaps.length ? `<div class="note gap"><b>Not yet meeting every requirement</b>${list(c.gaps)}</div>` : '')
    + `<table>${COLS}${asked(qs, c.questions.length)}</table>${fold(count(rest.length, 'question'), asked(rest, 0), 'mid')}`
    + `<table class="proved">${COLS}<tbody class="cols"><tr><th scope="col">Statement proved</th><th scope="col">How it was checked</th></tr></tbody>${groups.map((g) => group(g, g.statements.slice(0, keep))).join('')}</table>${fold(count(hidden, 'statement'), groups.map((g) => group(g, g.statements.slice(keep))).join(''), 'end')}`
    + note('Revised.', c.repaired)
    + `<dl class="srcs">${c.read.length ? `<dt>Key sources read in full</dt><dd>${c.read.length > 3 ? `<details><summary>${c.read.length} sources</summary>${list(c.read)}</details>` : list(c.read)}</dd>` : ''}`
    + (c.missing.length ? `<dt class="gap">Key sources not read in full</dt><dd>${list(c.missing.map(cited))}</dd>` : '')
    + `<dt>Minor sources not read in full</dt><dd>${c.minor.length ? `<details><summary>${c.minor.length} ${c.minor.length === 1 ? 'source' : 'sources'}</summary>${list(c.minor.map(cited))}</details>` : 'None'}</dd></dl></section>`;
}
