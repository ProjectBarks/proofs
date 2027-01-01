// Decides whether the statements of a proof can share one counter. They can when every reference in the text
// to a numbered statement is either clearly to one of the proof's own, and so can follow the new number, or
// clearly to other work.

export const SHARED = ['Theorem', 'Lemma', 'Corollary', 'Definition', 'Construction'];
// The kinds that the text of a proof numbers.
const OWN = ['Lemma', 'Definition'];

const WORD = '(?:[Tt]heorems?|[Tt]hms?\\.?|[Ll]emmas?|[Ll]emmata|[Ll]em\\.|[Dd]efinitions?|[Dd]efn?\\.|[Cc]orollar(?:y|ies)|[Cc]or\\.|[Cc]onstructions?)';
const SEP = '(?:,\\s*|,?\\s+(?:and|or|to|through)\\s+|\\s*[–-]\\s*)';
const ANY = new RegExp(`(?<![\\w-])(${WORD})(?:\\s|[*_]|no\\.|number|#)*(\\d+(?:${SEP}\\d+)*)(\\s?\\.\\d|[a-zA-Z]|\\(\\d)?`, 'g');
const kindOf = (w) => {
  const k = w.toLowerCase();
  return k.startsWith('th') ? 'Theorem' : k.startsWith('l') ? 'Lemma' : k.startsWith('d') ? 'Definition' : k.startsWith('cor') ? 'Corollary' : 'Construction';
};

const PLACE = '(?:paper|preprint|article|survey|thesis|dissertation|monograph|manuscript|book|source|original|note|memoir|version|edition|translation|reference|work)s?';
const OTHER = '(?:Theorems?|Propositions?|Corollar(?:y|ies)|Conjectures?|Sections?|Remarks?|Examples?|Problems?|Questions?|Claims?|Observations?|Lemmas?|Definitions?|§§?)';
const OPENER = /(?:^|[.!?:;(\n]\s*|\n[-*] |\u0004\s*)(?:\p{Lu}\p{Ll}+ly|\p{Lu}\p{Ll}+),\s*$/u;
const LOCATOR = '(?:\\s?\\((?:[ivx]+|[a-z]|\\d+)\\))*';

/** Whether a reference points into other work: 'out', 'in' or '' when unclear. */
function side(before, after, item, kind) {
  const a = after.replace(new RegExp(`^${LOCATOR}`), '');
  if (/^\s+(?:above|below|here|of (?:this|the present|our) (?:paper|proof|note|work)|in (?:this|the present|our) (?:paper|proof|note|work))\b/.test(a)) return 'in';
  if (/(?:\p{L}['’]s|\b(?:his|her|their|its|ibid\.?,?|op\. cit\.,?|loc\. cit\.,?))\s+$/u.test(before)) return 'out';
  if (new RegExp(`^\\s+(?:of|in|from)\\s+(?:\\[|\\u0003|arXiv|\\p{Lu}|their\\b|his\\b|her\\b|(?:van|von|de|di|du|del|da|le) \\p{Lu}|(?:the|that|this|a|an) (?:[\\w'’-]+ ){0,3}?${PLACE}\\b|the (?:cited|same|quoted|journal|published))`, 'u').test(a)) return 'out';
  if (new RegExp(`^\\s+(?:by|due to|of)\\s+\\p{Lu}`, 'u').test(a)) return 'out';
  if (/^\s*[(,]\s*(?:\[|\u0003|arXiv)/.test(a) || /^\s*\[\d/.test(a)) return 'out';
  // "(2020), 12–20, Lemma 3", "[4, Lemma 3]", "(Smith, Lemma 3)", "(Smith, Section 2, Lemma 3)".
  if (/(?:(?:1[6-9]|20)\d\d\)?|\d+[–-]+\d+|\]|\u0003|\bpp?\. ?\d+)[,:;]\s*$/.test(before) || /\[\s*(?:\d+|[A-Z][\w+]*\d*)\s*,[^\]\n]*$/.test(before)) return 'out';
  if (new RegExp(`\\(\\p{Lu}[^()]{0,60},\\s*$`, 'u').test(before) && !new RegExp(`\\((?:${OTHER}|See|Cf|Compare|By|In|For|As|The|This|If|When|With|Note|Recall|Apply|Use)\\b`).test(before.slice(before.lastIndexOf('(')))) return 'out';
  if (new RegExp(`${OTHER}\\s?[A-Z]?\\.?\\d+(?:\\.\\d+)+[,]?\\s*(?:,|and)?\\s*$`).test(before)) return 'out';
  if (new RegExp(`(?:Theorems?|Propositions?|Corollar(?:y|ies)|Conjectures?|Sections?|Remarks?) [\\d.]+(?:,|,? and)\\s*$`).test(before) && kind !== 'Theorem') return 'out';
  // "(Lemma 18)" in a list item that describes another work.
  if (/\($/.test(before) && /^\)/.test(a) && /\]|\u0003|\b(?:1[6-9]|20)\d\d\b/.test(item) && !/\b(?:our|we|here|this proof)\b/i.test(item)) return 'out';
  // What remains unclear.
  if (/\d[,:]\s*$/.test(before) && !new RegExp(`(?:Lemmas?|Definitions?) [\\d, and]+\d,\\s*$`).test(before)) return '';
  if (/\b\p{Lu}\p{Ll}+,\s*$/u.test(before) && !OPENER.test(before)) return '';
  if (/^\s+(?:ibid|loc\. cit|op\. cit|therein|in that\b|of that\b|from that\b)/.test(a) || /^\s+there\s*[.,;)]/.test(a)) return '';
  if (new RegExp(`^\\s+(?:of|in|from)\\s+the\\s+(?:[\\w'’-]+\\s+){0,2}(?:authors?|introduction|appendix|chapter|literature)\\b`).test(a)) return '';
  if (/\b(?:authors?|et al\.?)(?:['’]s?)?,?\s*$/.test(before)) return '';
  return 'in';
}

/**
 * Rewrites the references of one proof for a shared counter. `blocks` are its statements in order.
 * `mark(tex)` gives a placeholder for LaTeX text and `label(kind, n)` the label of a statement.
 * Returns { source } or { why } when some reference cannot be rewritten safely.
 */
export function renumber(source, blocks, { mark, label }) {
  const order = new Map(), counts = {};
  const seq = blocks.filter((b) => SHARED.includes(b.kind));
  seq.forEach((b, i) => { counts[b.kind] = (counts[b.kind] || 0) + 1; order.set(`${b.kind} ${counts[b.kind]}`, i); });
  // "Theorem 2" means one of our own only when a proof is headed that way.
  const own = new Set(OWN);
  for (const b of blocks) {
    const m = b.kind === 'Conclusion' && b.name.match(/^(?:Proof of )?(Theorem|Corollary) \d/);
    if (m && counts[m[1]] > 1) own.add(m[1]);
  }
  const has = (k, n) => order.has(`${k} ${n}`);
  const hits = (w, nums) => (nums.match(/\d+/g) || []).some((n) => has(kindOf(w), +n));
  const doubtful = (w, nums, suffix) => !suffix && hits(w, nums) && own.has(kindOf(w));

  // Formulas, code and links keep their text, so a reference inside one cannot follow.
  const held = [];
  const hold = (v, c = '\u0005') => `${c}${held.push(v) - 1}\u0002`;
  let why = '';
  const fixed = (v, c) => {
    for (const m of v.matchAll(ANY)) if (!why && doubtful(m[1], m[2], m[3])) why = `"${m[0]}" inside a formula, code or link`;
    return hold(v, c);
  };
  let s = source.replace(/\$\$[\s\S]+?\$\$|\$([^$\n](?:[^$]*?[^$\n\\])?)\$|`[^`\n]*`/g, (v) => fixed(v))
    .replace(/\[((?:[^\[\]\n]|\[[^\]\n]*\])+)\]\((https?:[^)\s]*(?:\([^)\s]*\)[^)\s]*)*|#[^)\s]*)\)/g, (v, _, u) => fixed(v, u[0] === '#' ? '\u0005' : '\u0003'));
  if (why) return { why };
  s = s.replace(/MARKX\d+X/g, (v) => hold(v, '\u0003'));

  // One view of the text with each held piece as a single sign, keeping offsets.
  const view = s.replace(/[\u0003\u0005]\d+\u0002/g, (v) => v[0].repeat(v.length)).replace(/^(#{3,4} [^\n]*)$/gm, (v) => v.replace(/[^\n]/g, '\u0004'));
  const ref = (k, n) => `\\ref{${label(k, n)}}`;

  // "Lemmas 2 to 6" stays a range unless a statement of another kind lies between; then it lists the runs.
  const list = (k, nums) => {
    const ns = nums.match(/\d+/g).map(Number), seps = nums.split(/\d+/).slice(1, -1);
    const span = (i) => /to|through|[–-]/.test(seps[i]);
    const broken = seps.some((_, i) => span(i) && order.get(`${k} ${ns[i + 1]}`) - order.get(`${k} ${ns[i]}`) !== ns[i + 1] - ns[i]);
    if (!broken) return nums.replace(/\d+/g, (n) => ref(k, +n)).replace(/–/g, '--');
    const all = [ns[0]];
    seps.forEach((_, i) => { if (span(i)) for (let n = ns[i] + 1; n < ns[i + 1]; n++) all.push(n); all.push(ns[i + 1]); });
    const runs = [];
    for (const n of all) {
      const r = runs.at(-1);
      if (r && n === r.at(-1) + 1 && order.get(`${k} ${n}`) === order.get(`${k} ${r.at(-1)}`) + 1) r.push(n); else runs.push([n]);
    }
    const out = runs.flatMap((r) => (r.length > 2 ? [`${ref(k, r[0])}--${ref(k, r.at(-1))}`] : r.map((n) => ref(k, n))));
    return out.length < 2 ? out[0] : `${out.slice(0, -1).join(', ')} and ${out.at(-1)}`;
  };

  let out = '', from = 0;
  for (const m of s.matchAll(ANY)) {
    const [all, word, nums, suffix] = m, k = kindOf(word), i = m.index, j = i + all.length;
    if (suffix || !hits(word, nums)) continue;
    const start = s.lastIndexOf('\n', i) + 1, end = s.includes('\n', j) ? s.indexOf('\n', j) : s.length;
    const line = s.slice(start, end), head = /^#{3,4} /.test(line);
    const before = view.slice(Math.max(head ? start : 0, i - 100), i), after = view.slice(j, Math.min(j + 80, head ? end : j + 80)).split(/\n[ \t]*\n|\u0004/)[0];
    const item = /^\s*(?:[-*]|\d+\.) /.test(line) ? s.slice(start, i).replace(/\u0003\d+\u0002/g, '\u0003') : '';
    const where = side(before, after, item, k);
    const say = (w) => ({ why: `"${all}": ${w}` });
    if (!own.has(k)) {
      // Theorems and corollaries cited by number are usually those of other work, unless the text says otherwise.
      if (where === 'in' && (counts[k] > 1 && /(?:\b(?:[Tt]his|[Tt]hat|[Ii]t|which) (?:is|gives|proves|implies|yields)|[Pp]roof of|[Hh]ypothes[ie]s of)\s+$/.test(before) || /^\s+(?:above|below)\b/.test(after))) return say('it may mean a statement of this proof');
      continue;
    }
    if (where === 'out') continue;
    if (!where) return say('unclear whether it means this proof');
    if (!new RegExp(`^${k === 'Corollary' ? 'Corollar(?:y|ies)' : `${k}s?`}\\s+\\d`).test(all)) return say('unusual form');
    const ns = nums.match(/\d+/g).map(Number);
    if (!ns.every((n) => has(k, n))) return say('some of these numbers are not in this proof');
    const plural = /s$/.test(word);
    if (ns.length > 1 && !plural && !/^\d+\s+(?:or|and)\s+\d+$/.test(nums)) return say('several numbers after a singular');
    if (ns.length === 1 && plural) return say('one number after a plural');
    if (/^\s*(?:\/|&|\+|ff\b|f\b|\s*(?:through|till|until|as well as|nor|resp\.?|respectively|and also|and\/or)\s*\d)/.test(after) || /^\s*(?:,|,?\s+(?:and|or|to))\s*(?:[*_]|\u0005)*\d/.test(after) || /^(?:[–—-]+|\.\.)\s*\d/.test(after)) return say('unusual list');
    const seps = nums.split(/\d+/).slice(1, -1);
    if (seps.some((x, q) => /to|through|[–-]/.test(x) && ns[q + 1] <= ns[q])) return say('backward range');
    if (head && !/^### Conclusion \|/.test(line)) return say('inside a heading');
    out += s.slice(from, i) + mark(`${word}~${list(k, nums)}`);
    from = j;
  }
  out += s.slice(from);
  const back = (x) => x.replace(/[\u0003\u0005](\d+)\u0002/g, (_, q) => back(held[q]));
  return { source: back(out) };
}
