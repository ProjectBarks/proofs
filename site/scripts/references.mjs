// One numbered list of references for an entry, merged from its source line, the citations in its record of
// checks and any related work given with it. Citations read "A. Author and B. Author, Title, Venue (year)".

const LINK = /\[((?:[^\[\]]|\[[^\]]*\])+)\]\((https?:\/\/(?:[^()\s]|\([^()\s]*\))+)\)/g;
const ID = '((?:[a-z-]+(?:\\.[A-Z]{2})?/\\d{7})|\\d{4}\\.\\d{4,5})(?:v\\d+)?';
const ARXIV = new RegExp(`(?:arxiv\\.org/(?:abs|pdf|html)/|arXiv:\\s*|10\\.48550/arXiv\\.)${ID}`, 'i');
const Y = '(?:1[6-9]\\d\\d|20\\d\\d)';
const YEAR = new RegExp(`(?<![\\d./:-])(${Y})(?![\\d/]|\\.\\d)`);
const MONTH = '(?:Jan(?:uary)?|Feb(?:ruary)?|Mar(?:ch)?|Apr(?:il)?|May|June?|July?|Aug(?:ust)?|Sep(?:t(?:ember)?)?|Oct(?:ober)?|Nov(?:ember)?|Dec(?:ember)?)\\.?';
const DATE = `(?:\\d{1,2} )?${MONTH}(?: \\d{1,2},?)? (${Y})`;
const PARTICLE = /^(?:van|von|der|den|de|del|della|di|da|dos|du|la|le|ten|ter|bin|al|el|St\.)$/i;
const NAMED = '(?:paragraphs?|sentences?|sentences|remark|remarks|discussion|question|questions|conjecture|conjectures|problem|problems|item|footnote|section|sections|subsection|sec\\.|chapter|chap\\.|appendix|part [A-Z\\d]|theorem|theorems|lemma|proposition|corollary|definition|definitions|example|equation|eq\\.|table|figure|fig\\.|claim|hypothesis|observation|abstract|introduction|conclusion|conclusions|concluding|outlook|future|numbering|unnumbered|obstacle|challenge)';
const LOCATOR = new RegExp(`^(?:(?:the |in |at |on |after |before |just |near |around |immediately |directly |last |first |second |third |fourth |fifth |final |closing |opening |end of |beginning of |start of |middle of |open |main |following |preceding |and )*${NAMED}(?![\\w-])|§|pp?\\.\\s*\\d|pages? \\d|\\d+\\.\\d+(?:\\.\\d+)*$|(?:with|for|as|where|which|quoted|restated|announced|announcing|translated|read|see|also|cf\\.|posed|stated|attributed|now|asked|taken|known|followed|following|including|together|after|before|and|or|a later|the same|same|text|list|bullet|lines? \\d|case)\\b|\\p{Ll}[^,]*\\b(?:before|after|in|of|following) (?:the )?(?:${NAMED}))`, 'iu');
const ASIDE = /^(?:with|for|as(?! (?:reproduced|quoted|given|printed))|where|which|quoted|restated|announced|announcing|translated|read|see|also|cf\.|posed|stated|attributed|now|asked|taken|known|a later|the same|same|numbering|together|including|followed)\b/i;
const PROCESS = /\b(?:copy|read|unread|out of reach|paywall\w*|could not|not (?:found|seen|opened|checked|available)|formali[sz]ed|left out|restored|missing|reviewers?|auditors?|searched|Lean|on paper|equation below|this proof|our)\b/i;
const HISTORY = /^(?:It is |Nearly|An? (?:earlier|\d{4})|Quoted|The (?:same|first|omitted|\d{4}|conjecture)|Numbering|This section|Restated|Earlier|Later|It gives)|\]\(http/;

// Masks math and links so that punctuation inside them is left alone.
function mask(s) {
  const held = [];
  const hold = (v) => `\u0001${held.push(v) - 1}\u0002`;
  const text = String(s || '').replace(/\s+/g, ' ').trim().replace(/\$[^$]+\$/g, (m) => hold({ math: m }))
    .replace(LINK, (_, t, url) => hold({ t, url }));
  const back = (x) => x.replace(/\u0001(\d+)\u0002/g, (_, i) => (held[i].math ?? `[${back(held[i].t)}](${held[i].url})`));
  const bare = (x) => x.replace(/\u0001(\d+)\u0002/g, (_, i) => held[i].math ?? back(held[i].t));
  const links = (x) => [...x.matchAll(/\u0001(\d+)\u0002/g)].map((m) => ({ ...held[m[1]], at: m.index, len: m[0].length })).filter((l) => l.url);
  return { text, back, bare, links };
}

// Splits at a separator outside parentheses.
function cut(s, sep) {
  const out = [];
  let depth = 0, from = 0;
  for (let i = 0; i < s.length; i++) {
    if (s[i] === '(') depth++;
    else if (s[i] === ')') depth = Math.max(0, depth - 1);
    else if (!depth && s.startsWith(sep, i)) { out.push(s.slice(from, i).trim()); from = i + sep.length; }
  }
  out.push(s.slice(from).trim());
  return out.filter(Boolean);
}

// Sentences, keeping initials and the abbreviations of journal names whole.
function sentences(s) {
  const out = [];
  let from = 0;
  for (const m of s.matchAll(/[.?!]\s+(?=[\p{Lu}"“(\u0001])/gu)) {
    const before = s.slice(from, m.index), next = s.slice(m.index + m[0].length);
    if (m[0][0] === '.') {
      if ((before.match(/\(/g) || []).length > (before.match(/\)/g) || []).length) continue;
      if (/(?:^|[\s.(-])(?:\p{Lu}|pp?|no|No|vol|Vol|Sec|sec|Ch|ch|Chap|chap|Fig|fig|Eq|eq|Thm|Th|cf|vs|al|ed|eds|Jr|St|Dr|Prof|approx|resp|incl|e\.g|i\.e|Math|Phys|Comp|Comput|Theor|Univ|Inst|Sci)$/u.test(before)) continue;
      // "Geom. Funct. Anal. 22": an abbreviated journal name runs on to its volume.
      const clause = before.split(/[,;(]/).at(-1).trim();
      if (/^(?:(?:in |In )?(?:\p{Lu}[\p{L}-]*\.?|of|and|for|the|de|für|des|der|on|&)\s?)+$/u.test(clause) && clause.split(' ').length <= 6
        && (/^(?:\p{Lu}[\p{L}-]*\.)/u.test(next) || /^(?:\p{Lu}[\p{L}-]*\.?\s){1,4}(?:\(?\d)/u.test(next) && !/^(?:See|Also|Restated|Related|Earlier|Here|The|It|This|Originally|Published)\b/.test(next))) continue;
    }
    out.push(s.slice(from, m.index + 1).trim());
    from = m.index + m[0].length;
  }
  out.push(s.slice(from).trim());
  return out.filter(Boolean);
}

const trim = (s) => s.replace(/^[\s,;:.]+|[\s,;:]+$/g, '').replace(/(?<!\b(?:al|etc|Jr|ed|eds|Inc)|\s\p{Lu})\.$/u, '').trim();
const norm = (s) => s.normalize('NFD').replace(/[\u0300-\u036f]/g, '').toLowerCase().replace(/\\[a-z]+|[^a-z0-9]+/g, '');
const arxivOf = (s) => s.match(ARXIV)?.[1] || '';
const arxivYear = (id) => {
  const y = id.match(/(?:^|\/)(\d\d)\d\d/)?.[1];
  return y ? String((+y > 90 ? 1900 : 2000) + +y) : '';
};
function key(url) {
  if (!url) return '';
  let m;
  if (arxivOf(url)) return `arxiv:${arxivOf(url)}`;
  if ((m = url.match(/zenodo(?:\.org\/(?:records?|api\/records)\/|\.)(\d+)/i))) return `zenodo:${m[1]}`;
  if ((m = url.match(/(?:doi\.org\/|doi:\s*)(10\.[^\s?#]+)/i))) return `doi:${m[1].toLowerCase()}`;
  if ((m = url.match(/hexagonmath\.org\/(\d{4}\.\d+)/i))) return `hexagon:${m[1]}`;
  if ((m = url.match(/mathoverflow\.net\/(?:questions|q)\/(\d+)/i))) return `mo:${m[1]}`;
  return url.replace(/^https?:\/\/(www\.)?/, '').replace(/[#?].*$/, '').replace(/\/$/, '').toLowerCase();
}

// ---- authors
const isName = (n) => {
  n = n.trim();
  if (!n || n.length > 45 || /[\d:;()\u0001$]/.test(n)) return false;
  const w = n.split(' ');
  return w.length <= 5 && w.every((x) => /^(?:d')?[\p{Lu}][\p{L}\p{M}.'’-]*$/u.test(x) || (PARTICLE.test(x) && w.length > 1)) && /^(?:d')?[\p{Lu}]/u.test(w.at(-1))
    && !/^(?:The|On|An?|Some|In|For|New|Open|Notes?|Proof|Problems?|Theory|Google|Formal|Sparse|Linear|Finite|Infinite|Random|Graph|Graphs|Modern|Introduction|Algebraic|Geometric|Discrete|Combinatorial|Computational|Quantum|Optimal|Fast|Simple|Exact|General)$/.test(w[0]);
};
const people = (s) => s.split(/,\s*(?:and\s+|&\s*)?|\s+and\s+|\s*&\s*/).map((x) => x.trim()).filter(Boolean);
const etal = (s) => s.replace(/,?\s*(?:and coauthors|and co-authors|and others|et al\.?)$/, ' et al.');
const names = (s) => {
  const l = people(etal(s).replace(/ et al\.$/, ''));
  return l.length > 0 && l.every(isName);
};
const joined = (s) => /\s(?:and|&)\s/.test(s);
const initialed = (s) => /^(?:\p{Lu}\.[ -]?)+/u.test(s);
const surname = (n) => {
  const w = n.split(' ');
  let i = w.length - 1;
  while (i > 0 && PARTICLE.test(w[i - 1])) i--;
  if (i > 1 && w[i] !== w.at(-1) && /^(?:de|di|du|da)$/.test(w[i])) i--;
  return w.slice(i).join(' ');
};
// Given names become initials, as in the AMS style.
const initials = (n) => {
  if (initialed(n)) return n;
  const last = surname(n), given = n.slice(0, n.length - last.length).trim();
  if (!given || /\.$/.test(last) || /\p{Ll}\p{Lu}/u.test(given.split(' ')[0]) && !/^Mc|^Mac|^De|^Le|^La|^Di|^O'/.test(given)) return n;
  const one = (g) => g.split('-').map((x) => (/^(?:\p{Lu}\.)+$/u.test(x) || !x ? x : `${[...x][0]}.`)).join('-');
  return `${given.split(' ').map(one).join(' ')} ${last}`;
};
function byline(s) {
  s = etal(trim(s));
  if (!names(s)) return s;
  const more = / et al\.$/.test(s), l = people(s.replace(/ et al\.$/, '')).map(initials);
  if (more) return `${l.join(', ')} et al.`;
  return l.length < 2 ? l[0] : `${l.slice(0, -1).join(', ')} and ${l.at(-1)}`;
}
const fuller = (a, b) => {
  const score = (s) => (s ? (names(s) ? 100 : 0) + people(s).filter((n) => n.includes(' ')).length * 5 + people(s).length : -1);
  return score(b) > score(a) ? b : a;
};
// How many leading parts of an unlinked citation are its authors.
function lead(ps) {
  let i = 0;
  while (i < ps.length - 1 && names(ps[i])) {
    const p = ps[i];
    if (i) {
      if (joined(ps[i - 1])) break;
      const ahead = ps.slice(i, i + 10), end = ahead.findIndex((x) => names(x) && joined(x));
      const runs = end >= 0 && ahead.slice(0, end).every(names);
      const full = people(p).every((n) => n.split(' ').length >= 2 && n.split(' ').length <= 3);
      if (!(initialed(p) || runs || (!initialed(ps[0]) && full && ps[0].includes(' ') && ps.length > i + 2))) break;
    }
    i++;
  }
  return i;
}

// ---- where it appeared
const isId = (t) => /^(?:arXiv|doi|DOI|hal-|HAL|SSRN|https?:)/.test(t) || /^\(?\d[\d.]*\)?$/.test(t);
const isDate = (t) => new RegExp(`^\\(?(?:${Y})(?:\\s*(?:,|;)?\\s*(?:revised|published|posted|preprint|v\\d|arXiv)[^)]*)?\\)?(?: (?:arXiv )?(?:version|preprint))?$`).test(t);
const isLocator = (t) => LOCATOR.test(t) && !/^(?:Proceedings|MathOverflow|Automata Exchange|in [\p{Lu}]|to appear|accepted|forthcoming|master|habilitation|doctoral|dissertation|thesis|preprint|lecture notes|survey|working|technical|manuscript|unpublished|unre)/u.test(t) && !/^pp?\.\s*\d+\s*[-–]\s*\d+$/.test(t);

// The venue, year and arXiv id in the text after a title, and the place cited inside the work.
function venue(rest, M, strict) {
  let year = '', arxiv = '', doi = '', loc = [];
  const kept = [];
  let inside = false;
  rest = rest.replace(new RegExp(DATE, 'g'), '$1').replace(/^\s*\(([^)]*)\)/, (_, x) => `, ${x.replace(/[,;]/g, ' ')}`).replace(new RegExp(`(${Y}\\)?):`), '$1,');
  for (const seg of cut(rest, ';')) {
    if (inside) break;
    let skip = false, fresh = kept.length > 0;
    for (let p of cut(seg, ',')) {
      p = trim(p);
      if (!p) continue;
      p = p.replace(/^(?:also |later )?published in /i, '').replace(/^[iI]n:? (?=[A-Z])/, 'in ');
      const plain = M.bare(p);
      if (/^(?:with an appendix|earlier version|revised as|now |read |seen |known |on joint work|which |announcing|quoted from|in preparation)/i.test(p)) {
        if (/^in preparation/.test(p)) kept.push(p);
        if (/earlier version|revised as|now /.test(p)) skip = true;
        continue;
      }
      if (skip) continue;
      if (/^published as /i.test(p)) continue;
      if (/^(?:journal|conference|full|extended) version$/i.test(p)) continue;
      const y = plain.replace(new RegExp(ARXIV.source, 'gi'), '').match(YEAR)?.[1] || '';
      const id = plain.match(/^\[?(?:doi:\s*|https?:\/\/doi\.org\/)(10\.\S+?)\]?$/i);
      if (!inside && (id || /^(?:arXiv|(?:draft |HAL )?preprint)\b/i.test(plain) && !new RegExp(`\\b${NAMED}`, 'i').test(plain) || isDate(plain) || /^version \d+/.test(plain))) {
        arxiv ||= arxivOf(M.back(p));
        if (id) doi ||= id[1];
        year ||= y;
        if (/HAL/.test(plain)) kept.push(plain);
        continue;
      }
      const edited = /\(eds?\.?\)$/.test(kept.at(-1) || '');
      if (!edited && (isLocator(plain) || (inside && !/^(?:no\.|vol\.|article)/i.test(plain)))) {
        inside = true;
        if (ASIDE.test(plain)) { if (!strict) continue; break; }
        if (strict && !/restat|\bof \p{Lu}[^,]*,|\[/u.test(plain)) arxiv ||= arxivOf(M.back(p));
        loc.push(plain);
        continue;
      }
      arxiv ||= arxivOf(M.back(p));
      p = plain.replace(/\s*\((?:arXiv:[^)]*|[^)]*(?:first version|alone|revised|accepted|not read|journal reference)[^)]*)\)/g, '').replace(new RegExp(`^(${Y}) \\((?:revised|published|preprint).*\\)$`), '$1');
      if (isDate(p)) { year ||= p.match(YEAR)[1]; continue; }
      p = p.replace(/^(?:unreviewed|unrefereed|unrefereed|informal) /i, '').replace(/,?\s+and (?:his|her|their|related|other|a) .*$/, '');
      if (fresh) { kept[kept.length - 1] += `; ${p}`; fresh = false; } else kept.push(p);
    }
  }
  let v = kept.join(', ').replace(/\((\d{4})\) (\d)/, '($1), $2').replace(/(^|[\s:,])(\d+)-(\d+)/g, '$1$2–$3').replace(/\bpp?\.\s*(?=\d+–)/, '');
  const own = v.match(YEAR)?.[1];
  if (own) year = own;
  else if (v && year) v = `${v} (${year})`;
  return { venue: v, year, arxiv, doi, loc: loc.join(', ') };
}

const titleOk = (t) => t.length >= 8 && !isId(t) && !/^(?:the |a |an |this |that |his |her |their |its )?(?:\d{4} )?(?:source|paper|preprint|thesis|article|version|journal version|conference version|authors' preprint|shorter paper|link|here|full version|manuscript|note|slides|talk|post|result|work|website|page)$/i.test(t) && !/^\d{4}\b/.test(t) && !/^(?:article|paper|chapter|note|talk|journal version|problem) (?:in|on|at|of)\b/.test(t);
const VENUE = /thesis|dissertation|Press|Birkhäuser|Springer|Wiley|Verlag|University|Lecture Notes|Proceedings|Journal|Handbook|Technical Report|Publications \d|\b(?:J|Math|Proc|Trans|Ann|Adv|Bull|Invent|Geom|Combin|Soc|Ser|Lect|Notes?)\./;

// One citation: authors, title, link, venue and year, and `loc`, the place cited. Null when it has no such shape.
function parse(raw, strict = false) {
  const M = mask(raw);
  let [first, ...after] = sentences(M.text);
  if (!first) return null;
  first = first.replace(/^[^\u0001]*?\b(?:restated|restatement|stated|posed|given|formulated|asked|quoted|is due|due) (?:by|in|to) (?=\p{Lu})/iu, '')
    .replace(/^(?:See also|Also|see also|also|cf\.|earlier|Earlier|Originally|originally|later|Later|and|and in|in|by) /, '')
    .replace(/^[A-Za-z' -]{3,40}:\s+(?=\p{Lu})/u, '');
  const ls = M.links(first);
  let authors = '', title = '', url = '', rest = '';
  const l0 = ls[0], head = l0 ? first.slice(0, l0.at) : '';
  if (l0 && /,\s*$/.test(head) && titleOk(M.bare(l0.t)) && !cut(head, ',').some((x) => /^(?:in |In )/.test(x) || YEAR.test(x) || isLocator(x))) {
    authors = trim(head); title = M.back(l0.t); url = l0.url; rest = first.slice(l0.at + l0.len);
    if (authors.length > 400 || /\d{4}|:/.test(authors)) return null;
  } else {
    const ps = cut(first, ',');
    const i = lead(ps);
    if (!i) return null;
    authors = ps.slice(0, i).join(', ');
    let j = i;
    // "Problems, questions, and conjectures": a title may run over commas.
    const runs = (p, k) => /^(?:and|or) \p{Ll}/u.test(p) || (ps.slice(k + 1, k + 3).some((x) => /^(?:and|or) \p{Ll}/u.test(x)) && /^\p{Ll}/u.test(p) && !/\d/.test(p));
    const stop = (p, k) => !runs(p, k) && (isDate(p) || isLocator(p) || /^(?:arXiv|doi:|https?:|[iI]n:? [A-Z]|unpublished|preprint|manuscript|to appear|forthcoming|submitted|accepted|talk\b|lecture\b)/.test(p)
      || (VENUE.test(p) && !/^(?:On|A|An|The) /.test(p)) || YEAR.test(p.replace(/\u0001\d+\u0002/g, '')) || M.links(p).length > 0);
    const t = [];
    while (j < ps.length && (!t.length || !stop(ps[j], j))) t.push(ps[j++]);
    let tt = t.join(', ');
    rest = ps.slice(j).join(', ');
    const tail = tt.match(/\s*\(([^)]*(?:1[6-9]\d\d|20\d\d|in preparation|unpublished)[^)]*)\)\.?$/);
    if (tail) { tt = tt.slice(0, tail.index); rest = [tail[1].split(';')[0].replace(/,/g, ' '), rest].filter(Boolean).join(', '); }
    title = trim(M.bare(tt)).replace(/^'(.*)'$/, '$1');
    // "J.-P. Serre, Ann. of Math. 92 (1970)" names no title.
    if (/^(?:\p{Lu}\p{L}*\.? (?:of |and |for )?)*\p{Lu}?\p{L}*\.? ?\d+$/u.test(title) && /\./.test(title)) return null;
    if (M.links(tt).length || !titleOk(title) || !/^[\p{Lu}$"“‘\d]/u.test(title) || VENUE.test(title) && YEAR.test(title) || /^(?:Two|Three|Several|Other|Related|Later)\b/.test(title)) return null;
    const l = M.links(rest).find((x) => !titleOk(M.bare(x.t)) || /Automata Exchange|version|preprint/.test(x.t) || isLocator(M.bare(x.t)) || /^(?:in|In) /.test(rest));
    if (l && !/web\.archive\.org/.test(l.url)) url = l.url;
  }
  const v = venue(rest, M, strict);
  const arxiv = arxivOf(url) || v.arxiv || (!strict ? arxivOf(M.back(rest).replace(/earlier version.*$/, '')) : '');
  if (!url && arxiv) url = `https://arxiv.org/abs/${arxiv}`;
  if (!url && v.doi) url = `https://doi.org/${v.doi}`;
  title = trim(title).replace(/^["“](.*)["”]$/, '$1');
  return { authors: M.bare(authors), title: title[0].toUpperCase() + title.slice(1), url, venue: v.venue, year: v.year || arxivYear(arxiv), arxiv, loc: v.loc, after: after.map(M.back) };
}

// Several citations written as one.
function many(raw) {
  const M = mask(raw);
  const out = [];
  for (const seg of cut(M.text, ';')) {
    for (const p of seg.split(/(?<=[\w)\u0002]),\s+and\s+(?:by |in )?(?=\p{Lu}[^,\u0001]*(?:,[^,\u0001]*)*,\s*(?:\u0001|\p{Lu}[^,]{15,}))/u)) {
      const s = M.back(p);
      if (out.length && !parse(s)) { if (!/^(?:restated|see|cf|earlier|later|also|in |cases)/i.test(p)) out[out.length - 1] += `; ${s}`; }
      else out.push(s);
    }
  }
  return out;
}

const sameTitle = (a, b) => {
  const x = norm(a), y = norm(b);
  return x && y && (x === y || (Math.min(x.length, y.length) > 15 && (x.startsWith(y) || y.startsWith(x))));
};
function find(list, c) {
  const k = key(c.url);
  return list.find((r) => (k && r.keys.has(k)) || (c.arxiv && r.keys.has(`arxiv:${c.arxiv}`)))
    || list.find((r) => c.title && sameTitle(r.title, c.title) && !(r.arxiv && c.arxiv && r.arxiv !== c.arxiv)
      && (norm(r.title) === norm(c.title) || !(k && r.url && !r.arxiv && !c.arxiv && !k.startsWith('doi:') && !key(r.url).startsWith('doi:'))));
}
function add(list, c, rank) {
  let r = find(list, c);
  if (!r) { r = { authors: '', title: '', url: '', venue: '', year: '', arxiv: '', keys: new Set(), rank, n: list.length }; list.push(r); }
  r.rank = Math.min(r.rank, rank);
  for (const k of [key(c.url), c.arxiv && `arxiv:${c.arxiv}`]) if (k) r.keys.add(k);
  r.authors = fuller(r.authors, c.authors || '');
  if (!r.title || (c.title && sameTitle(r.title, c.title) && ((c.title.includes('$') && !r.title.includes('$')) || (rank < 3 && c.title.length > r.title.length && norm(c.title).startsWith(norm(r.title)))))) r.title = c.title || r.title;
  r.url ||= c.url || '';
  r.arxiv ||= c.arxiv || '';
  if (c.venue && !r.venue && !(rank > 2 && r.rank < rank)) { r.venue = c.venue; r.year = c.year || r.year; }
  else if (!r.venue) r.year ||= c.year || '';
  return r;
}
function loose(list, raw, rank) {
  const M = mask(raw), l = M.links(M.text)[0];
  const r = add(list, { title: '', url: l?.url || '', arxiv: arxivOf(raw) }, rank);
  const id = arxivOf(l?.url || '');
  r.raw ||= trim(raw).replace(/\s*\((?:with )?label [^)]*\)|,? (?:with )?label [\w:.-]*\w/g, '').replace(/\.? Number counted from[^.]*\.?/, '')
    .replace(/\.?\s*\[Link\]\(([^)]+)\)/, (_, u) => (id ? `. [arXiv:${id}](${u})` : `. [Link](${u})`));
  return r;
}

// The place inside a work, without the work's own name.
function place(loc) {
  const work = `(?:(?:the\\s+)?(?:${Y}\\s+)?(?:(?:arXiv|HAL)\\s+)?(?:preprint|version)(?:\\s+version)?(?:\\s+arXiv:\\s*${ID})?|(?:the\\s+)?arXiv:\\s*${ID}|(?:the\\s+)?(?:conference|journal|published|authors'?) (?:version|preprint|manuscript|copy))`;
  return trim(loc.replace(new RegExp(`\\s+(?:of|in|from)\\s+${work}(?!\\s*\\d)`, 'g'), '')
    .replace(/\s*\((?:asked|conjecture added|added|same|posted|revised|numbering)[^)]*\)/g, '').replace(new RegExp(`\\s*\\((?:${DATE}|${Y})[^)]*\\)`, 'g'), '')
    .replace(/\s+,/g, ',').replace(/,\s*,/g, ','));
}

// Notes that explain the notation of a quotation.
const gloss = (after) => after.filter((s) => (/^Here\b/.test(s) ? !/\]\(http/.test(s) : !PROCESS.test(s) && !HISTORY.test(s)))
  .map((s) => s.replace(/ written (\$[^$]+\$) below/, ' written $1 here')).join(' ');

function cite(r) {
  const t = r.title.replace(/\.+$/, '');
  const title = r.url ? `[${t}](${r.url})` : t.includes('*') ? t : `*${t}*`;
  const id = r.arxiv ? `arXiv:${r.arxiv}` : '';
  const where = r.venue ? [r.venue, id] : id ? [`${id}${r.year ? ` (${r.year})` : ''}`] : r.year ? [`(${r.year})`] : [];
  const s = [byline(r.authors), title, ...where].filter(Boolean).join(', ').replace(/, \((\d{4})\)$/, ' ($1)');
  return /[.?!]$/.test(s) ? s : `${s}.`;
}

// The same work in parts, for the references of a PDF.
function work(r) {
  const { url = '', arxiv = '' } = r, keys = [...(r.keys || [])];
  if (!r.title) return { raw: r.raw, url, arxiv, keys };
  const by = etal(trim(r.authors || '')), known = names(by);
  return {
    authors: !by ? [] : known ? people(by.replace(/ et al\.$/, '')).map(initials) : [by],
    more: known && / et al\.$/.test(by),
    sort: known ? people(by.replace(/ et al\.$/, '')).map(surname).join(' ') : '',
    names: known ? people(by.replace(/ et al\.$/, '')).map(surname) : [], keys,
    title: r.title.replace(/\.+$/, ''), url, venue: r.venue || '', year: r.year || '', arxiv,
  };
}

// {refs: [markdown], works, quotes: [{quote, n, loc, gloss, where}]}. `parts` lists {source, questions, read, related, minor, relied}.
export function references(parts) {
  const list = [], quotes = [];
  const each = (k) => parts.flatMap((p) => p[k] || []);
  for (const s of each('read')) for (const one of many(s)) { const c = parse(one); c ? add(list, c, 1) : loose(list, one, 1); }

  for (const p of parts) {
    let last = null;
    for (const q of p.questions || []) {
      const quote = q.quote.replace(/^["“]|["”]$/g, '');
      if (quotes.some((x) => x.quote === quote)) continue;
      const M = mask(q.where);
      const same = M.text.match(/^(?:the )?(?:same (?:paper|source|work|article)|ibid\.?)\s*,?\s*/i);
      let r = null, loc = '', after = [];
      if (same) {
        const [first = '', ...more] = sentences(M.text.slice(same[0].length));
        const l = M.links(first)[0];
        r = (l && find(list, { url: l.url })) || last;
        loc = M.bare(first); after = more.map(M.back);
      } else {
        const c = parse(q.where, true);
        if (c) {
          r = add(list, c, 0);
          ({ loc, after } = c);
        } else {
          const [first = '', ...more] = sentences(M.text);
          const l = M.links(first)[0];
          r = (l && (find(list, { url: l.url }) || (!isLocator(l.t) && add(list, { title: M.back(l.t), url: l.url, arxiv: arxivOf(l.url) }, 0)))) || null;
          if (r) { loc = M.bare(cut(first.slice(l.at + l.len), ',').filter(isLocator).join(', ')); after = more.map(M.back); }
        }
      }
      last = r || last;
      quotes.push({ quote, r, loc: place(loc), gloss: gloss(after), where: r ? '' : q.where });
    }
  }

  for (const p of parts) {
    if (!p.source || p.source === 'Not recorded') continue;
    // A bare link after the text belongs to the first work named.
    const tail = p.source.match(/\s*\[Link\]\((https?:[^)]+)\)\s*$/);
    const src = tail ? p.source.slice(0, tail.index) : p.source;
    const M = mask(src);
    const known = M.links(M.text).some((l) => find(list, { url: l.url })) || (arxivOf(src) && find(list, { arxiv: arxivOf(src) }));
    const recorded = (p.questions || []).length > 0;
    let n = 0;
    sentences(M.text).forEach((s, i) => {
      for (const one of many(M.back(s).replace(/^.*?\b(?:is taken from|taken from) /i, ''))) {
        const c = parse(one, true);
        if (!c) continue;
        if (!n && tail && !c.url && !M.links(M.text).length && !arxivOf(src)) { c.url = tail[1]; c.arxiv = arxivOf(c.url); c.year ||= arxivYear(c.arxiv); }
        n++;
        if (!recorded && n > 1 && !c.url && !c.year) continue;
        if (find(list, c) || !recorded || (!i && (!known || c.url)) || c.url) add(list, c, i && recorded ? 1 : 0);
      }
    });
    if (!n && !known && !recorded) loose(list, p.source, 0);
    else if (!n && !known && !list.some((r) => r.rank === 0)) loose(list, p.source, 0);
  }

  // A citation given with the entry is the last word on that work.
  for (const s of each('related')) {
    const c = parse(s);
    if (!c) { loose(list, s, 2); continue; }
    const r = add(list, c, 2);
    Object.assign(r, { authors: c.authors, title: c.title, url: c.url || r.url });
    if (c.venue) Object.assign(r, { venue: c.venue, year: c.year });
  }
  // Further works count only when the record itself relies on them.
  const relied = parts.map((p) => p.relied || '').join(' ');
  for (const s of each('minor')) for (const one of many(s)) {
    const c = parse(one);
    if (!c || !(c.url || (c.year && c.venue)) || /unpublished|preparation|forthcoming|expected|submission|talk|draft|lecture\b|;/i.test(c.venue)) continue;
    const who = people(c.authors).map(surname);
    if (find(list, c) || (who.length && relied.includes(who[0]) && (who.length === 1 || relied.includes(who.at(-1))))) add(list, c, 3);
  }

  const at = (r) => quotes.findIndex((q) => q.r === r) + 1 || 1e9;
  const order = [...list].sort((a, b) => a.rank - b.rank || (a.rank ? 0 : at(a) - at(b)) || a.n - b.n);
  return {
    refs: order.map((r) => (r.title ? cite(r) : /[.?!]$/.test(r.raw) ? r.raw : `${r.raw}.`)),
    works: order.map(work),
    quotes: quotes.map((q) => ({ quote: q.quote, n: q.r ? order.indexOf(q.r) + 1 : 0, loc: q.loc, gloss: q.gloss, where: q.where })),
  };
}

// ---- Works cited by the abstract of a PDF

// Ends of sentences in "A. Author. Title. Venue 1 (2020), 2–3."
const ends = (s) => [...s.matchAll(/[.?!]["”*]?\s+(?=[\p{L}"“(\u0001*\d$])/gu)].map((m) => ({ at: m.index + 1, next: m.index + m[0].length }));
const GIVEN = /(?:^|[\s,(-])(?:Ya|Yu|Ye|Sh|Ch|Zh|Kh|Th|Ph|Ts|Dz|Ju|Vl|Sz|Gy|Zs|Cs)$/;
const ABBR = /(?:^|[\s.(-])(?:vs|St|Dr|Prof|Jr|al|eds?|Vol|vol|No|no|cf|approx|resp|transl|Ph\.D|e\.g|i\.e)$/u;
const closed = (s) => (s.match(/\(/g) || []).length <= (s.match(/\)/g) || []).length;
// Whether the text after a title looks like the place it appeared.
const placed = (s) => /^[*\d(]|^[iI]n:? |^to appear|^accepted|^forthcoming|preprint|manuscript|thesis|dissertation/i.test(s.slice(0, 30)) || VENUE.test(s.slice(0, 60)) || YEAR.test(s.slice(0, 120).split(/\.\s+(?=\p{Lu}\p{Ll}{3,}\s+\p{Ll})/u)[0]) || /^\p{Lu}\p{L}*\./u.test(s);

// Where the title at the start of `s` ends.
function titleEnd(s) {
  const all = ends(s).filter((e) => closed(s.slice(0, e.at)));
  const star = all.find((e) => s[e.next] === '*');
  if (star && !s.slice(0, star.at).includes('*')) return star;
  return all.find((e, i) => {
    const b = s.slice(0, e.at - 1), rest = s.slice(e.next), later = all[i + 1];
    if (s[e.at - 1] === '.') {
      if (ABBR.test(b) || GIVEN.test(b)) return false;
      // "mixing I. Proc. ..." ends the title; "on R. Schwartz's" does not.
      if (/(?:^|[\s.(-])\p{Lu}$/u.test(b) && !(/\s[IVX]$/.test(b) && placed(rest) && !/^\p{Lu}\p{Ll}*[’']/u.test(rest))) return false;
      if (/^\p{Ll}/u.test(rest) && !placed(rest)) return false;
    }
    // "Symbolic dynamics II. Sturmian trajectories. Amer. J. Math.": a subtitle belongs to the title.
    const seg = later && s.slice(e.next, later.at);
    const after = later && s.slice(later.next);
    return !(seg && !placed(seg) && !/\d/.test(seg.replace(/\u0001\d+\u0002/g, '')) && seg.split(' ').length > 2 && !/^\p{Lu}\p{Ll}{1,7}$/u.test(seg.split(' ').at(-1)) && placed(after) && !/^\p{Lu}\p{Ll}*\.?\s*\(?\d/u.test(after));
  });
}

// One entry of the form "A. Author and B. Author. Title. *Venue* 1 (2020), 2–3. [doi:..](..)".
function entry(raw) {
  const M = mask(raw);
  let s = M.text;
  const ls = M.links(s), arxiv = arxivOf(raw);
  const url = ls.find((l) => !/web\.archive\.org/.test(l.url))?.url || (arxiv ? `https://arxiv.org/abs/${arxiv}` : '');
  const keys = [...ls.map((l) => key(l.url)), arxiv && `arxiv:${arxiv}`].filter(Boolean);
  // The authors end at the first full stop that follows a surname.
  const a = ends(s).find((e) => {
    const b = s.slice(0, e.at - 1);
    if (/^\p{Ll}/u.test(s.slice(e.next))) return false;
    return !/(?:^|[\s.(-])(?:\p{Lu}|St)$/u.test(b) && !GIVEN.test(b);
  });
  const by = a ? s.slice(0, a.at - (/(?:et al|Jr)\.$/.test(s.slice(0, a.at)) ? 0 : 1)) : '';
  if (!a || !names(by) ) {
    const c = parse(raw.replace(/\*/g, ''));
    if (!c || !(c.url || c.year)) return { raw, url, arxiv, keys };
    // "Siegen 1979, ..., Springer, 1980, 331–339" appeared in 1980.
    const last = [...raw.matchAll(new RegExp(`, (${Y})(?=,|$)`, 'g'))].at(-1)?.[1];
    return { ...c, year: last || c.year, venue: last && c.venue && !c.venue.includes(last) ? `${c.venue} (${last})` : c.venue, url: c.url || url, arxiv: c.arxiv || arxiv, keys };
  }
  s = s.slice(a.next);
  let title, rest;
  const it = s.match(/^\*([^*]+?)(\.?)\*([.,]?)\s*/);
  if (it) { title = it[1]; rest = s.slice(it[0].length); }
  else {
    const e = titleEnd(s);
    title = e ? s.slice(0, e.at).replace(/\.$/, '') : trim(s); rest = e ? s.slice(e.next) : '';
  }
  if (M.links(title).length || title.length < 4) return { raw, url, arxiv, keys };
  const dated = title.match(new RegExp(`\\s*\\((${Y})\\)(?:,\\s*(.*))?$`));
  if (dated && !rest.trim().replace(/\u0001\d+\u0002|[\s.,]/g, '')) { title = title.slice(0, dated.index); rest = dated[1]; }
  // The venue runs up to the first link or the end of its sentence.
  const l = M.links(rest)[0];
  if (l) rest = /[.:,(]\s*$/.test(rest.slice(0, l.at)) || isId(M.bare(l.t)) ? rest.slice(0, l.at) : rest;
  rest = M.bare(rest).replace(/\*/g, '').replace(/^[iI]n:? /, '').replace(/\s*\(?$/, '');
  const stop = ends(rest).find((e) => {
    const b = rest.slice(0, e.at - 1), clause = b.split(/[;,]\s*/).at(-1);
    return YEAR.test(b) && !ABBR.test(b) && closed(b) && !/(?:transl|trans)\.[^,;]*$/.test(b) && !(/^\p{Lu}\p{Ll}{1,5}$/u.test(clause) && /^\p{Lu}/u.test(rest.slice(e.next)));
  });
  if (stop) rest = rest.slice(0, stop.at);
  let v = trim(rest).replace(/\.$/, '').replace(/(\d)\((\d)/, '$1 ($2').replace(/(?<![\w-])(\d+)-(\d)/g, '$1–$2');
  v = v.replace(/,\s*(?:Theorems?|Lemmas?|Propositions?|Sections?|Chapters?|Problems?|Conjectures?) [\dA-Z.]+$/, '');
  const year = v.match(YEAR)?.[1] || '';
  if (v === year || new RegExp(`^${DATE}$`).test(v) || /^(?:arXiv )?preprint,? ?(?:\(?\d{4}\)?)?$/i.test(v)) v = '';
  return { authors: by, title: M.bare(title), url, venue: v, year: year || arxivYear(arxiv), arxiv, keys };
}

/** The works of a PDF with those that its abstract cites added. `cited` maps labels to entries; `at` maps each label to its index in `works`. */
export function extend(works, cited) {
  const out = [...works], at = {};
  const keysOf = (w) => new Set([...(w.keys || []), key(w.url), w.arxiv && `arxiv:${w.arxiv}`].filter(Boolean));
  const index = out.map((w) => ({ title: w.title || '', url: w.url, arxiv: w.arxiv, keys: keysOf(w) }));
  for (const [label, raw] of Object.entries(cited || {})) {
    const c = entry(raw);
    let r = index.find((r) => c.keys.some((k) => r.keys.has(k))) || find(index, c);
    if (r) {
      const i = index.indexOf(r), w = out[i];
      for (const k of c.keys) r.keys.add(k);
      // The fuller record fills what the shorter one lacks.
      const x = c.title ? work(c) : {};
      out[i] = { ...w, keys: [...r.keys] };
      if (!w.title && x.title) out[i] = { ...x, keys: [...r.keys] };
      else if (x.title) {
        if (!w.names?.length && x.names.length || w.more && !x.more && x.names.length >= w.names?.length) Object.assign(out[i], { authors: x.authors, more: x.more, sort: x.sort, names: x.names });
        if (!w.venue && x.venue) Object.assign(out[i], { venue: x.venue, year: x.year || w.year });
        out[i].arxiv ||= x.arxiv; out[i].url ||= x.url; out[i].year ||= x.year;
      }
    } else {
      r = { title: c.title || '', url: c.url, arxiv: c.arxiv, keys: new Set(c.keys) };
      index.push(r);
      out.push({ ...work(c), keys: c.keys });
    }
    at[label] = index.indexOf(r);
  }
  return { works: out, at };
}

export { key as workKey };
