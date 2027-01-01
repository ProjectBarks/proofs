// Finds the mentions of listed works in the text of a proof and marks them for numbered citations.
// A mention is marked only when it names exactly one listed work.

const MATH = /\$\$[\s\S]+?\$\$|\$([^$\n](?:[^$]*?[^$\n\\])?)\$/g;
const LINK = /\[((?:[^\[\]\n]|\[[^\]\n]*\])+)\]\((https?:\/\/(?:[^()\s]|\([^()\s]*\))+|#[^)\s]*)\)/g;
const ID = '((?:[a-z-]+(?:\\.[A-Z]{2})?/\\d{7})|\\d{4}\\.\\d{4,5})(?:v\\d+)?';
const Y = '(?:1[6-9]\\d\\d|20\\d\\d)';
const fold = (s) => s.normalize('NFD').replace(/[\u0300-\u036f]/g, '').toLowerCase().replace(/ı/g, 'i').replace(/ł/g, 'l').replace(/[’`]/g, "'");
const norm = (s) => fold(s).replace(/\\[a-z]+|[^a-z0-9]+/g, '');
const esc = (s) => s.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');

const KIND = '(?:Theorems?|Lemmas?|Propositions?|Corollar(?:y|ies)|Conjectures?|Definitions?|Remarks?|Questions?|Problems?|Hypothes[ie]s|Claims?|Examples?|Observations?|Facts?|Sections?|Subsections?|Chapters?|Appendix|Tables?|Figures?|Algorithms?|Equations?|Conditions?|Open [Pp]roblems?|Open [Qq]uestions?)';
const NO = '(?:[A-Z]{0,2}\\.?\\d+(?:\\.\\d+)*[a-z]?(?:\\([a-z0-9]{1,4}\\))*|[A-H](?![\\w-]))';
const NOS = `${NO}(?:(?:, |,? and | or | to | ?[–-] ?)${NO})*`;
const LOC = `(?:${KIND} ${NOS}(?:(?:, | and |,? and )${KIND} ${NOS})*|§§? ?${NOS}|\\(\\d+(?:\\.\\d+)+\\))`;
const WORK = '(?:paper|preprint|article|survey|thesis|monograph|manuscript|book|note)';
// What authors do in a work.
const SAID = 'prove show ask conjecture pose introduce state restate observe note study define establish consider construct raise give obtain write report suggest propose formulate claim remark mention record leave settle determine improve investigate examine discuss describe expect suspect predict wonder answer disprove refute classify characterize characterise address recall explain argue announce post publish demonstrate resolve correct initiate coin reprove survey present provide analyze analyse extend generalize generalise derive reduce verify confirm find build use call compute apply adapt treat handle identify combine follow develop design achieve reach attain exhibit produce evaluate estimate assume require need cite quote say'.split(' ');
const ODD = { give: 'gave given', write: 'wrote written', leave: 'left', find: 'found', build: 'built', show: 'showed shown', say: 'said' };
const forms = (v) => {
  const stem = v.replace(/e$/, ''), y = /[^aeiou]y$/.test(v) && v.slice(0, -1);
  const ed = ODD[v] ? ODD[v].split(' ') : [y ? `${y}ied` : `${stem}ed`];
  return [v, y ? `${y}ies` : /(?:s|sh|ch)$/.test(v) ? `${v}es` : `${v}s`, ...ed];
};
const VERB = `(?:(?:had|has|have|also|later|first|earlier|independently|already|then|recently|originally|explicitly|subsequently|further) )?(?:${SAID.flatMap(forms).join('|')})(?![\\w-])`;
// A single name is cited only before a verb that reports what the work says.
const STRONG = new RegExp(`^(?:\\w+ )?(?:${SAID.slice(0, 45).flatMap(forms).join('|')})$`);

const DONE = `(?:${SAID.flatMap((v) => forms(v).slice(2)).join('|')}|known|left open)`;
const BY = new RegExp(`(?:\\b(?:due|goes back|go back|going back|attributed|according) to|\\b(?:[Ff]ollowing|[Cc]ompare|[Ss]ee(?: also)?|[Cc]f\\.)|\\b${DONE}(?: (?:earlier|later|first|also|independently|originally|explicitly|recently|already))? by|\\b(?:comes?|came|taken|borrowed|adapted|adopted|derived|drawn) from)\\s+$`);
const OF = /\b(?:methods?|approach|arguments?|proofs?|constructions?|bounds?|results?|theorems?|lemmas?|conjectures?|questions?|problems?|algorithms?|reductions?|techniques?|criterion|test|framework|strategy|scheme|analysis|examples?|counterexamples?|characteri[sz]ation|estimates?|inequality|formula|recursion|procedure|notion|definition|observation|remark|expectation|hypothesis|conditions?|work|paper|preprint|article|survey|thesis|monograph|manuscript|book|note|study|exposition|version|formulation|statement|setting|notation|terminology|sense|ideas?|tools?|solution|sorting|sums|pruning|embedding|decomposition|representation|classification|generali[sz]ation|extension|refinement|improvement|variant|list|relaxation|obstruction|approximation)\s+(?:of|by|from|in)\s+$/;

const INITIALS = '(?:(?:\\p{Lu}\\p{Ll}?\\.[ -]?)+\\s*)';
const CAP = "(?:(?:van|von|der|den|de|del|della|di|da|du|le|la|ten|ter) )*(?:d')?\\p{Lu}[\\p{L}\\p{M}]*(?:[-'’]\\p{L}+)*";

/** Marks in `source` the mentions of `works` ({names, authors, more, year, arxiv, title, venue, key}).
 * `mark(keys, locator)` gives the placeholder to put in the text. `cite(url)` gives the key of a linked work. */
export function mentions(source, works, { mark, cite }) {
  const held = [];
  const hold = (v) => `\u0001${held.push(v) - 1}\u0002`;
  let s = source.replace(MATH, (m) => hold({ m })).replace(/`[^`\n]*`/g, (m) => hold({ m })).replace(LINK, (m, t, url) => hold({ m, t, url }));
  const back = (x) => x.replace(/\u0001(\d+)\u0002/g, (_, i) => back(held[i].m));
  const at = (x) => [...x.matchAll(/\u0001(\d+)\u0002/g)].map((m) => ({ ...held[m[1]], i: m.index, len: m[0].length }));
  const links = (x) => at(x).filter((l) => l.url);

  const groups = index(works);
  const known = (title, url) => (url && cite(url)) || works.find((w) => w.title && same(w.title, back(title)))?.key || '';
  const arxiv = new Map(works.filter((w) => w.arxiv).map((w) => [w.arxiv.replace(/v\d+$/, ''), w.key]));

  // Works that the text cites in full. One that is not listed makes its authors' names ambiguous.
  const full = [];
  const FULL = new RegExp(`(${INITIALS}${CAP}(?: ${CAP})?(?:,? (?:and )?${INITIALS}${CAP}(?: ${CAP})?)*)(?: et al\\.)?,? \\(?(\\u0001\\d+\\u0002|\\*[^*\\n]{6,}\\*|[A-Z][^,\\n\\u0001]{8,160}(?=, [^\\n]{0,80}${Y}))`, 'gu');
  for (const m of s.matchAll(FULL)) {
    const l = links(m[2])[0];
    const title = l ? l.t : m[2];
    if (m[2][0] === '\u0001' && !l) continue;
    const after = s.slice(m.index + m[0].length, m.index + m[0].length + 120);
    const id = after.split(/\u0001|;|\n/)[0].match(new RegExp(`arXiv:\\s*${ID}`))?.[1];
    const key = known(title, l?.url) || (id && arxiv.get(id)) || '';
    full.push({ who: fold(m[1]), count: m[1].split(/,? and |, /).length, key, year: after.match(new RegExp(`\\b${Y}\\b`))?.[0] || '' });
  }
  const has = (who, n) => new RegExp(`(?:^|[^\\p{L}-])${esc(n)}(?![\\p{L}-])`, 'u').test(who);
  const others = (g) => full.filter((f) => !g.works.some((w) => w.key === f.key) && g.names.every((n) => has(f.who, n)) && (g.etal || f.count === g.names.length));

  // Picks the one work a mention means.
  const pick = (g, year) => {
    const fits = (w) => !year || years(w).includes(year);
    const ws = g.works.filter(fits);
    if (ws.length !== 1) return '';
    if (others(g).some((f) => !year || !f.year || f.year === year)) return '';
    return ws[0].key;
  };

  const done = new Set();
  const out = s.split(/(\n[ \t]*\n|\n(?=[-*] |\d+\. ))/).map((para) => {
    if (!para.trim()) return para;
    // A heading that only names the authors of a conjecture.
    const head = para.match(/^(### (Conjecture|Theorem|Lemma|Corollary) \| )([^\n]+)(?=\n|$)/);
    if (head) {
      const m = head[3].match(new RegExp(`^(.+?)(?:,? (${Y}))?$`));
      const g = groups.find((g) => new RegExp(`^(?:${g.re})$`, 'u').test(m[1]));
      const k = g && (head[2] === 'Conjecture' || m[2]) && pick(g, m[2]);
      if (k) { done.add(k); para = `${head[1]}${m[1]} ${mark([k])}${para.slice(head[0].length)}`; }
    }
    // A paragraph that spells out a citation needs no number.
    if (new RegExp(FULL.source, 'u').test(para) || /\p{Lu}\. \p{Lu}\p{Ll}/u.test(para) && (links(para).length || /\*[^*\n]{12,}\*/.test(para))) return para;
    const here = new Set(links(para).map((l) => cite(l.url)).filter(Boolean));
    const put = (k, loc) => { here.add(k); done.add(k); return `\u0003${mark([k], loc && back(loc))}`; };

    // arXiv identifiers.
    para = para.replace(new RegExp(`(\\[)?arXiv:\\s*${ID}(\\])?( \\(${Y}\\))?`, 'g'), (all, open, id, close, _, i) => {
      const k = arxiv.get(id), pre = para.slice(Math.max(0, i - 60), i);
      // After a title it is part of a spelled-out citation.
      if (!k || !open !== !close || /(?:\u0002|\*|\d),\s*$/.test(pre)) return all;
      return put(k);
    });

    for (const g of groups) {
      const re = new RegExp(`(?<![\\p{L}\\p{M}\\d'’\\-–\\u0002])(?:${g.re})(?![\\p{L}\\p{M}\\d\\-–])`, 'gu');
      let res = '', from = 0;
      for (const m of para.matchAll(re)) {
        const i = m.index, j = i + m[0].length;
        if (i < from) continue;
        const before = para.slice(Math.max(0, i - 120), i), after = para.slice(j, j + 160);
        const lineStart = para.lastIndexOf('\n', i) + 1;
        if (/^#{3,4} /.test(para.slice(lineStart, i))) continue;
        if (partial(before, after, g)) continue;
        const sentence = sentenceAt(para, i, j);
        // The same sentence may already point at the work.
        if (links(sentence).some((l) => cite(l.url) || !/^#/.test(l.url)) || /\u0003/.test(sentence) && g.works.some((w) => here.has(w.key))) continue;
        const hit = context(before, after, g);
        if (!hit) continue;
        const k = pick(g, hit.year);
        if (!k) continue;
        if (here.has(k) && !hit.loc && !hit.year) continue;
        if (done.has(k) && hit.weak) continue;
        const name = m[0];
        let text;
        switch (hit.form) {
          case 'after': text = `${name} ${put(k, hit.loc)}`; break;
          case 'inside': text = put(k, hit.loc); break;
          case 'of': text = `${hit.loc} of ${name} ${put(k)}`; break;
          case 'later': text = `${name}${hit.keep} ${put(k)}`; break;
          default: throw new Error(`unknown citation form ${hit.form}`);
        }
        let pre = para.slice(from, i);
        from = j + (hit.eat || 0);
        // "([3, Section 2])" reads better as "[3, Section 2]".
        if (hit.form === 'inside' && pre.endsWith('(') && para[from] === ')') { pre = pre.slice(0, -1); from++; }
        res += pre + text;
      }
      para = res + para.slice(from);
    }
    return para;
  });
  return back(out.join('')).replace(/\u0003/g, '');
}

const same = (a, b) => {
  const x = norm(a), y = norm(b);
  return x.length > 8 && y.length > 8 && (x === y || Math.min(x.length, y.length) > 18 && (x.startsWith(y) || y.startsWith(x)));
};
const years = (w) => {
  const a = (w.arxiv || '').match(/(?:^|\/)(\d\d)\d\d/)?.[1];
  return [String(w.year || ''), a && String((+a > 90 ? 1900 : 2000) + +a)].filter(Boolean);
};

// One entry for each way of naming a set of authors.
function index(works) {
  const map = new Map();
  const add = (names, re, w, etal = false) => {
    const id = `${names.map(fold).sort().join('|')}${etal ? '+' : ''}`;
    if (!map.has(id)) map.set(id, { names: names.map(fold), re: new Set(), works: [], etal, n: etal ? 3 : names.length });
    const g = map.get(id);
    g.re.add(re);
    if (!g.works.includes(w)) g.works.push(w);
  };
  const spell = (n) => {
    const plainN = n.normalize('NFD').replace(/[\u0300-\u036f]/g, '');
    const forms = new Set([n, plainN]);
    for (const f of [...forms]) if (/^\p{Ll}/u.test(f)) forms.add(f[0].toUpperCase() + f.slice(1));
    return `(?:${[...forms].map((f) => esc(f).replace(/['’]/g, "['’]")).join('|')})`;
  };
  const list = (ns) => (ns.length === 1 ? ns[0] : `${ns.slice(0, -1).join(', ')},? (?:and|&) ${ns.at(-1)}`);
  for (const w of works) {
    const ns = (w.names || []).map((n) => n.replace(/,? Jr\.?$/, ''));
    if (!ns.length || ns.some((n) => n.length < 2 || !/\p{Lu}/u.test(n))) continue;
    const sp = ns.map(spell);
    if (!w.more) {
      add(ns, list(sp), w);
      if (ns.length === 2) add(ns, list([...sp].reverse()), w);
      if (ns.length > 1 && ns.length < 5) add(ns, sp.join('[–-]'), w);
    }
    if (ns.length > 2 || w.more) add([ns[0]], `${sp[0]}(?:,? et al\\.| and (?:co-?authors|collaborators|others))`, w, true);
  }
  // Longer lists first, so that "A, B and C" wins over "B and C".
  return [...map.values()].map((g) => ({ ...g, re: [...g.re].join('|') })).sort((a, b) => b.names.length - a.names.length || b.etal - a.etal);
}

const OPENERS = /^(?:In|On|At|By|For|As|If|So|But|And|Or|Then|Thus|Hence|Here|Now|Later|Earlier|Meanwhile|First|Second|Third|Last|Indeed|However|Moreover|Also|Likewise|Instead|Otherwise|Therefore|Overall|Together|Again|Next|Yet|Still|While|When|Where|Since|Because|Although|Though|Whereas|Unlike|Like|Besides|Beyond|Before|After|Until|Once|Following|Compare|See|Recall|Note|Observe|Consider|Take|Use|Using|Apply|Applying|With|Without|From|To|Of|Both|Either|Neither|Only|Even|Just|The|This|That|These|Those|We|It|Our|What|Which|Who|How|Why|Whether|Does|Did|Do|Is|Are|Was|Were|Can|Could|Should|Would|Will|May|Might|Must|Let|Suppose|Assume|Given|Further|Today|Soon|Long|Much|Well|Far)$/;

// Whether the names found are only part of a longer list, or carry a given name or initials.
function partial(before, after, g) {
  const b = before.replace(/\s+$/, ' ');
  if (/(?:^|[\s(.])\p{Lu}\p{Ll}?\.\s*$/u.test(b)) return true;
  const prev = b.match(new RegExp(`(${CAP})(,? and |, | & | with |–|-| )$`, 'u'));
  if (prev && !OPENERS.test(prev[1]) && !/ly$/.test(prev[1])) {
    // "A and B and C, D and E": two complete lists side by side are fine.
    const two = /and $/.test(prev[2]) && g.n > 1 && new RegExp(`${CAP}(?: and |, ${CAP} and )${CAP},? and $`, 'u').test(b);
    if (!two) return true;
  }
  if (new RegExp(`^(?:,? and |, | & | with | and co| et al| and (?:co-?authors|collaborators|others|his|her|their))(?:${INITIALS})?${CAP}`, 'u').test(after)) {
    const two = g.n > 1 && new RegExp(`^,? and ${CAP}(?:, ${CAP})*,? and ${CAP}`, 'u').test(after);
    if (/^, (?!and )/.test(after) ? new RegExp(`^(?:, (?:${INITIALS})?${CAP})+,? and (?:${INITIALS})?${CAP}`, 'u').test(after) : !two) return true;
  }
  if (/^ (?:et al|and (?:co-?authors|collaborators|others|his |her |their ))/.test(after) && !g.etal) return true;
  if (new RegExp(`^ ${CAP}`, 'u').test(after) && !new RegExp(`^ ${KIND}`, 'u').test(after)) return true;
  return false;
}

function sentenceAt(p, i, j) {
  const cutAt = /(?<!\b(?:al|cf|e\.g|i\.e|vs|pp?|Sec|Thm|Eq|Fig|No|no|\p{Lu}))[.?!]["”)]?\s|\n/gu;
  let a = 0, b = p.length;
  for (const m of p.matchAll(cutAt)) {
    if (m.index < i) a = m.index + m[0].length;
    else if (m.index >= j - 1) { b = m.index + 1; break; }
  }
  return p.slice(a, b);
}

const R = (s) => new RegExp(s, 'u');
const AFTER_LOC = R(`(?:${LOC})\\s+(?:of|in|from|by)\\s+$`);
const POSS = "^['’]s?\\s+";
const P_LOC = R(`${POSS}(${LOC})`);
const P_WORK = R(`${POSS}((?:(${Y}) |(?:original|earlier|later|same|joint|survey|first|second) )?(${WORK}))(?![\\w-])`);
const PAREN_Y = R(`^ \\((${Y})\\)`);
const PAREN_LOC = R(`^ \\((?:(${Y}), )?(${LOC})\\)`);
const PAREN_IN = R(`^, (?:(${Y}), )?(${LOC})(?=[);])`);
const PAREN_IN_Y = R(`^, (${Y})(?=[);])`);

const SUBJ = R(`^,?(?: in (${Y}),?)? (${VERB})`);

// What may follow a mention. Anything else, such as a title in italics, leaves it alone.
const END = /^(?:$|[.;:)]|,(?!\s*[*_])|\s+(?:[a-z]+|\u0001)|\s+\()/;

// How a mention is used, or null when it does not clearly point at a work.
function context(before, after, g) {
  let m;
  const one = g.n === 1;
  // A year named elsewhere in the sentence may point at another work.
  const stray = (rest) => new RegExp(`\\b${Y}\\b`).test(`${before.split(/[.;]\s/).at(-1)} ${rest.split(/[.;]\s|\.$/)[0]}`);
  const loc = AFTER_LOC.test(before);
  if ((m = after.match(PAREN_Y))) return { form: 'after', year: m[1], eat: m[0].length };
  if ((m = after.match(PAREN_LOC))) return { form: 'after', year: m[1], loc: m[2], eat: m[0].length };
  if (/[(;]\s*(?:see |cf\. |e\.g\.,? )?$/.test(before)) {
    if ((m = after.match(PAREN_IN))) return { form: 'inside', year: m[1], loc: m[2], eat: m[0].length };
    if ((m = after.match(PAREN_IN_Y))) return { form: 'inside', year: m[1], eat: m[0].length };
  }
  if ((m = after.match(P_LOC))) {
    if (stray(after.slice(m[0].length)) || !END.test(after.slice(m[0].length)) || /^\s+(?:of|in|from)\s+(?:\p{Lu}|the (?:same|source|paper))/u.test(after.slice(m[0].length))) return null;
    return { form: 'of', loc: m[1], eat: m[0].length };
  }
  if ((m = after.match(P_WORK))) {
    const rest = after.slice(m[0].length);
    if (!m[2] && stray(rest) || /^(?:original|earlier|later|first|second) /.test(m[1]) || /^ (?:on|with|about|of \d|from|in \d|for)\b/.test(rest) || !END.test(rest)) return null;
    return { form: 'later', year: m[2], keep: m[0], eat: m[0].length };
  }
  if (/^['’]/.test(after)) return null;
  if (loc) return stray(after) || !END.test(after) ? null : { form: 'after' };
  if (!one && /^ and /.test(after) && BY.test(before)) return { form: 'after' };
  if ((m = after.match(SUBJ))) {
    const rest = after.slice(m[0].length);
    if (/^,/.test(m[0]) && !m[1]) return null;
    if (one && !STRONG.test(m[2])) return null;
    if (!m[1] && stray(rest)) return null;
    if (/\b(?:later|earlier|subsequent|another|separate|different|other|previous|prior|forthcoming|unpublished) (?:paper|work|article|preprint|note|version)/.test(rest.split(/[.;]\s/)[0])) return null;
    return { form: 'after', year: m[1] };
  }
  if ((m = after.match(R(`^, who (${VERB})`))) && !stray(after)) return one && !STRONG.test(m[1]) ? null : { form: 'after' };
  if (!END.test(after) || stray(after)) return null;
  if (BY.test(before)) {
    if (one && /(?:[Ff]ollowing|[Cc]ompare|[Ss]ee(?: also)?|[Cc]f\.)\s+$/.test(before)) return null;
    return { form: 'after' };
  }
  if (!one && (OF.test(before) || /\u0003\S*\s+and\s+$/.test(before) && /\b(?:[Cc]ompare|[Ss]ee)\b/.test(before))) return { form: 'after', weak: true };
  return null;
}

/** Turns the bracketed citations of an abstract, such as [3], [3, Theorem 2], [2; 5, p. 4] and [2]–[6], into marks.
 * `key(label)` gives the key of the work a label names. */
export function brackets(source, key, mark) {
  const held = [];
  const hold = (v) => `\u0001${held.push(v) - 1}\u0002`;
  const back = (x) => x.replace(/\u0001(\d+)\u0002/g, (_, i) => back(held[i]));
  const s = source.replace(MATH, (v) => hold(v)).replace(/`[^`\n]*`/g, (v) => hold(v)).replace(LINK, (v) => hold(v));
  const span = (a, b) => (/^\d+$/.test(a) && /^\d+$/.test(b) && +b > +a && b - a < 100 ? Array.from({ length: b - a + 1 }, (_, i) => String(+a + i)) : null);
  const keys = (ls) => { const ks = ls?.map(key); return ks?.every(Boolean) ? ks : null; };
  return back(s.replace(/(?<![\w\\])\[([^\[\]\n]+)\](?!\()(?:\s*[–-]+\s*\[(\d+)\])?/g, (all, body, to) => {
    if (to) { const ks = keys(span(body.trim(), to)); return ks ? mark(ks) : all; }
    const groups = [];
    for (const part of body.split(';')) {
      const ws = part.split(',').map((w) => w.trim()), ks = [];
      while (ws.length) {
        const r = ws[0].match(/^(\d+)\s*[–-]+\s*(\d+)$/), k = keys(r ? span(r[1], r[2]) : [ws[0]]);
        if (!k) break;
        ks.push(...k); ws.shift();
      }
      if (!ks.length) return all;
      groups.push({ ks, loc: back(ws.join(', ')) });
    }
    if (groups.every((g) => !g.loc)) return mark(groups.flatMap((g) => g.ks));
    return groups.length === 1 ? mark(groups[0].ks, groups[0].loc) : mark(groups);
  }));
}
