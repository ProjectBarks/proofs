// The record of how an entry was checked: checks/<id>.json. checks/_earlier.json lists entries made before records were required.
import fs from 'node:fs';
import path from 'node:path';
import { references } from './references.mjs';

const esc = (s) => String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
const read = (f) => (fs.existsSync(f) ? JSON.parse(fs.readFileSync(f, 'utf8')) : null);
const folder = (dir) => path.resolve(dir, '..', 'checks');

// An entry added since the rule stays off the page until its record passes.
export const withheld = (dir, id) => {
  const earlier = read(path.join(folder(dir), '_earlier.json'));
  return Boolean(earlier) && !earlier.includes(id) && read(path.join(folder(dir), `${id}.json`))?.verdict !== 'pass';
};

const writer = (r, errors) => (s) => { try { return r.inline(s); } catch (e) { errors.push(e.message); return esc(s); } };

export function loadChecks(file, id, r) {
  const c = read(path.join(folder(path.dirname(file)), `${id}.json`));
  if (!c) return null;
  const errors = [], t = writer(r, errors);
  const cites = (l = []) => l.map((s) => s.cite);
  return {
    cited: { questions: c.questions, read: [...(c.sources_read || []), ...cites(c.key_unread)], minor: cites(c.minor_unread) },
    how: c.statements.map((s) => s.how).join(' '),
    statements: c.statements.map((s) => ({ statement: t(s.statement), how: t(s.how), lean: Boolean(s.lean) })),
    paper: c.paper,
    hold: c.hold ? esc(c.hold) : '',
    gaps: c.verdict === 'pass' ? [] : (c.gaps?.length ? c.gaps : ['Its checks are incomplete.']).map(t),
    errors,
  };
}

const uniq = (l) => [...new Set(l)];

// A combined entry shows the records of its parts together.
export function joinChecks(sections) {
  const cs = sections.map((s) => s.member.checks);
  if (!cs.some(Boolean)) return null;
  const got = cs.filter(Boolean);
  return {
    groups: sections.map((s, i) => ({ n: i + 1, id: s.of, label: s.label, statements: s.member.checks?.statements || [] })).filter((g) => g.statements.length),
    hold: got.find((c) => c.hold)?.hold || '',
    gaps: uniq([...got.flatMap((c) => c.gaps), ...(cs.every(Boolean) ? [] : ['The checks of one part are not recorded yet.'])]),
    errors: [],
  };
}

// The line on how a proof was checked, without what the table below it already says.
function summary(s, table) {
  s = String(s || '').trim().replace(/each row of the table/, 'each statement below').replace(/\b(proof|argument) below\b/g, '$1 above');
  if (table) s = s.replace(/^(?:The whole proof is checked in Lean 4 and independently verified|Lean(?: 4)? (?:dis)?proof,? independently checked)(?:\.|$)\s*/, '');
  return !s || /[.?!]$/.test(s) ? s : `${s}.`;
}

// What only a proof's own page shows: the quoted questions, one list of references and how it was checked.
// `parts` lists {source, checked, related, checks}.
export function details(parts, checks, r, own = '') {
  // A citation that cannot be drawn stays as plain text.
  const t = (s) => { try { return r.inline(s); } catch { return esc(s.replace(/\$|MATHX/g, '')); } };
  const paper = checks?.paper;
  const { refs, works, quotes } = paper ? { refs: paper.references, works: [], quotes: [] } : references(parts.map((p) => ({ source: p.source, related: p.related, ...p.checks?.cited, relied: `${p.checked || ''} ${p.checks?.how || ''}` })));
  const groups = (checks?.groups || [{ statements: checks?.statements || [] }]).filter((g) => g.statements.length);
  const notes = parts.map((p) => summary(p.checked, p.checks?.statements.length));
  return {
    refs: refs.map(t),
    works,
    quotes: quotes.map((q) => ({ quote: t(q.quote), n: q.n, loc: q.loc && t(q.loc), gloss: q.gloss && t(q.gloss), where: q.where && t(q.where) })),
    groups: groups.map((g) => ({ ...g, note: g.id ? t(notes[g.n - 1]) : '' })),
    notes: (checks?.groups ? [summary(own, true), ...parts.map((p, i) => (p.checks?.statements.length ? '' : notes[i]))] : notes).filter(Boolean).map(t),
    hold: checks?.hold || '', gaps: checks?.gaps || [],
  };
}

const list = (l) => `<ul>${l.map((x) => `<li>${x}</li>`).join('')}</ul>`;

// Neighbouring statements checked the same way share one cell.
const rows = (l) => l.map((s, i) => {
  let n = 1;
  while (l[i + n]?.how === s.how) n++;
  const again = i && l[i - 1].how === s.how;
  return `<tr><td>${s.statement}</td><td class="${s.lean ? 'in-lean' : 'off-lean'}${again ? ' again' : ''}"${!again && n > 1 ? ` rowspan="${n}"` : ''}>${s.how}</td></tr>`;
}).join('');
const group = (g) => `<tbody>${g.id ? `<tr class="of-part"><th colspan="2" scope="rowgroup"><b>${g.n}</b><a href="#${g.id}">${g.label}</a>${g.note ? `<span class="why">${g.note}</span>` : ''}</th></tr>` : ''}${rows(g.statements)}</tbody>`;
const from = (q) => (q.n ? `[<a href="#ref-${q.n}">${q.n}</a>${q.loc ? `, ${q.loc}` : ''}]${q.gloss ? `. ${q.gloss}` : ''}` : q.where);

export const DETAILS = 'references';

// `extra` is markup that closes the section.
export function detailsMarkup(d, extra = '') {
  const part = (name, html) => (html ? `<section class="part"><h3>${name}</h3>${html}</section>` : '');
  const body = part(d.quotes.length > 1 ? 'Original questions' : 'Original question', d.quotes.map((q) => `<div class="asked"><q>${q.quote}</q><span class="why">${from(q)}</span></div>`).join(''))
    + part('References', d.refs.length ? `<ol class="refs">${d.refs.map((x, i) => `<li id="ref-${i + 1}"><span>[${i + 1}]</span><div>${x}</div></li>`).join('')}</ol>` : '')
    + part('How it was checked', (d.hold ? `<p class="note hold">${d.hold}</p>` : '')
      + (d.gaps.length ? `<div class="note gap"><b>Not yet meeting every requirement</b>${list(d.gaps)}</div>` : '')
      + d.notes.map((n) => `<p>${n}</p>`).join('')
      + (d.groups.length ? `<table><colgroup><col class="wide"><col></colgroup><tbody class="cols"><tr><th scope="col">Statement proved</th><th scope="col">Check</th></tr></tbody>${d.groups.map(group).join('')}</table>` : ''))
    + extra;
  return body ? `<section class="checks" id="${DETAILS}" aria-label="References and checks">${body}</section>` : '';
}
