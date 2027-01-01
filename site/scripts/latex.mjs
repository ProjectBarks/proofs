// Turns a proof's Markdown into a LaTeX article in the style of the American Mathematical Society:
// the amsart class, which brings amsmath and amsthm, and references in the form amsplain writes.
import MarkdownIt from 'markdown-it';
import { brackets, mentions } from './cite.mjs';
import { SHARED, renumber } from './numbering.mjs';
import { extend, workKey } from './references.mjs';

const md = new MarkdownIt({ html: false, typographer: true });
const DISPLAY = /\$\$([\s\S]+?)\$\$/g, INLINE = /\$([^$\n](?:[^$]*?[^$\n\\])?)\$/g;
const HELD = /MATHX(\d+)X/g;

const STYLES = {
  plain: ['Theorem', 'Lemma', 'Corollary', 'Conjecture'],
  definition: ['Definition', 'Construction'],
  remark: ['Remark'],
};
const KINDS = Object.values(STYLES).flat();
const env = (kind) => kind.toLowerCase();
// Statements share one counter when the references in the text can follow it. Otherwise lemmas and definitions keep
// the numbers the text cites, and theorems and corollaries get numbers when there are several. Conjectures and
// remarks stay unnumbered, since "Conjecture 1" in the text usually means a conjecture of other work.
const CITED = ['Lemma', 'Definition', 'Part'];

// Colors of the page, darkened for paper. They are kept only where the text names them.
const INK = { blue: '11,110,153', gold: '154,103,0', teal: '15,123,108', red: '192,57,43', green: '61,122,31' };
const COLOR = /\\(blue|gold|teal|red|green)(?![a-zA-Z])\s*/g;

// ---------- Characters ----------

const ESC = { '\\': '\\textbackslash{}', '{': '\\{', '}': '\\}', '$': '\\$', '&': '\\&', '#': '\\#', '%': '\\%', '_': '\\_', '^': '\\textasciicircum{}', '~': '\\textasciitilde{}',
  '<': '\\textless{}', '>': '\\textgreater{}', '|': '\\textbar{}', '“': '``', '”': "''", '‘': '`', '’': "'", '–': '--', '—': '---', '…': '\\ldots{}', '\u00a0': '~', '\u2009': '\\,', '\u200b': '' };
const SYMBOLS = Object.fromEntries(`≡equiv ≺prec ≻succ ∼sim ⊥perp ⪯preceq ⪰succeq ≃simeq ∣mid ≪ll ≫gg ≍asymp ∥parallel ⋈bowtie ⌣smile ⊑sqsubseteq ⊒sqsupseteq ≐doteq ⌢frown ∋ni ∝propto ⊢vdash ⊣dashv ⋅cdot ℵaleph ∀forall ℏhbar ∃exists ∇nabla ♭flat ℓell ♮natural ♣clubsuit ℘wp ♯sharp ♢diamondsuit ℜRe ♡heartsuit ℑIm ♠spadesuit ∓mp ⊖ominus ⊎uplus ⊓sqcap ∗ast ⊔sqcup ◯bigcirc ∙bullet ≀wr ⨿amalg ⟵longleftarrow ⇐Leftarrow ⟸Longleftarrow ⟶longrightarrow ⇒Rightarrow ⟹Longrightarrow ↔leftrightarrow ⟷longleftrightarrow ⇔Leftrightarrow ⟺Longleftrightarrow ↦mapsto ⟼longmapsto ↗nearrow ↩hookleftarrow ↪hookrightarrow ↘searrow ↼leftharpoonup ⇀rightharpoonup ↙swarrow ↽leftharpoondown ⇁rightharpoondown ↖nwarrow ⇌rightleftharpoons ≮nless ⪇lneq ≨lneqq ⋦lnsim ⪉lnapprox ⊀nprec ⋠npreceq ⋨precnsim ⪹precnapprox ≁nsim ∤nmid ⊬nvdash ⊭nvDash ⋪ntriangleleft ⋬ntrianglelefteq ⊊subsetneq ⫋subsetneqq ≯ngtr ⪈gneq ≩gneqq ⋧gnsim ⪊gnapprox ⊁nsucc ⋡nsucceq ⋩succnsim ⪺succnapprox ≆ncong ∦nparallel ⊯nVDash ⋫ntriangleright ⋭ntrianglerighteq ⊋supsetneq ⫌supsetneqq ⊮nVdash ⪵precneqq ⪶succneqq ⊴unlhd ⊵unrhd ↚nleftarrow ↛nrightarrow ⇍nLeftarrow ⇏nRightarrow ↮nleftrightarrow ⇎nLeftrightarrow △vartriangle ▽triangledown ◊lozenge ∡measuredangle ∄nexists ℧mho ℲFinv ⅁Game ‵backprime ▲blacktriangle ▼blacktriangledown ■blacksquare ⧫blacklozenge ★bigstar ∢sphericalangle ∁complement ╱diagup ╲diagdown □square ✓checkmark ℶbeth ℸdaleth ℷgimel ϝdigamma ϰvarkappa ≦leqq ⩽leqslant ⪕eqslantless ≲lesssim ⪅lessapprox ≊approxeq ⋖lessdot ⋘lll ≶lessgtr ⋚lesseqgtr ⪋lesseqqgtr ≑Doteq ≓risingdotseq ≒fallingdotseq ∽backsim ⋍backsimeq ⫅subseteqq ⋐Subset ⊏sqsubset ≼preccurlyeq ⋞curlyeqprec ≾precsim ⪷precapprox ⊲vartriangleleft ⊨vDash ⊪Vvdash ≏bumpeq ≎Bumpeq ≧geqq ⩾geqslant ⪖eqslantgtr ≳gtrsim ⪆gtrapprox ⋗gtrdot ⋙ggg ≷gtrless ⋛gtreqless ⪌gtreqqless ≖eqcirc ≗circeq ≜triangleq ≈approx ⫆supseteqq ⋑Supset ⊐sqsupset ≽succcurlyeq ⋟curlyeqsucc ≿succsim ⪸succapprox ⊳vartriangleright ⊩Vdash ≬between ⋔pitchfork ◀blacktriangleleft ∴therefore ∍backepsilon ▶blacktriangleright ∵because ≂eqsim ∔dotplus ∖setminus ⋒Cap ⋓Cup ⩞doublebarwedge ⊟boxminus ⊞boxplus ⋇divideontimes ⋉ltimes ⋊rtimes ⋋leftthreetimes ⋌rightthreetimes ⋏curlywedge ⋎curlyvee ⊝circleddash ⊛circledast ⊺intercal ⊠boxtimes ⇢dashrightarrow ⇠dashleftarrow ⇇leftleftarrows ⇆leftrightarrows ⇚Lleftarrow ↞twoheadleftarrow ↢leftarrowtail ↫looparrowleft ⇋leftrightharpoons ↶curvearrowleft ↺circlearrowleft ↰Lsh ⇈upuparrows ↿upharpoonleft ⇃downharpoonleft ⊸multimap ↭leftrightsquigarrow ⇉rightrightarrows ⇄rightleftarrows ↠twoheadrightarrow ↣rightarrowtail ↬looparrowright ↷curvearrowright ↻circlearrowright ↱Rsh ⇊downdownarrows ↾upharpoonright ⇂downharpoonright ⇝rightsquigarrow ⇛Rrightarrow ∠angle ∞infty ΓGamma ΔDelta ΘTheta ΛLambda ΞXi ΠPi ΣSigma ΥUpsilon ΦPhi ΨPsi ΩOmega ¬neg ⊤top ∅emptyset αalpha βbeta γgamma δdelta ϵepsilon ζzeta ηeta θtheta ιiota κkappa λlambda μmu νnu ξxi πpi ρrho σsigma τtau υupsilon ϕphi χchi ψpsi ωomega εvarepsilon ϑvartheta ϖvarpi ϱvarrho ςvarsigma φvarphi ∘circ ÷div ±pm ×times ∩cap ∪cup ∧wedge ∨vee √surd ⟨langle ⟩rangle ≅cong ≥geq ←leftarrow ∈in ⊂subset ⊃supset ⊆subseteq ⊇supseteq ⊈nsubseteq ⊉nsupseteq ≤leq →rightarrow ≱ngeq ≰nleq space ⊼barwedge ⊻veebar ⊙odot ⊕oplus ⊗otimes ∂partial ⊘oslash ⊚circledcirc ⊡boxdot ⋄diamond ⋆star ◃triangleleft ▹triangleright ⌊lfloor ⌋rfloor ⌈lceil ⌉rceil ↑uparrow ⇑Uparrow ↓downarrow ⇓Downarrow ↕updownarrow ⇕Updownarrow ∐coprod ⋁bigvee ⋀bigwedge ⨄biguplus ⋂bigcap ⋃bigcup ∫int ∬iint ∭iiint ∏prod ∑sum ⨂bigotimes ⨁bigoplus ⨀bigodot ∮oint ⨆bigsqcup ⋱ddots ≠neq ∉notin ⟂perp ⌜ulcorner ⌝urcorner ⌞llcorner ⌟lrcorner ∷dblcolon ∹eqcolon ≔coloneqq ≕eqqcolon ⩴Coloneqq ⋯cdots •bullet ◁triangleleft ▷triangleright ⋮vdots`
  .split(' ').map((s) => [s[0], `\\${s.slice(1)} `]));
Object.assign(SYMBOLS, { '−': '-', '′': "'", '″': "''", '∎': '\\blacksquare ', '◇': '\\Diamond ', '‖': '\\| ', '√': '\\surd ', '°': '^\\circ ', 'µ': '\\mu ', '∕': '/', '∶': ':', '‐': '-', '‑': '-', '‒': '-', '∙': '\\bullet ',
  '⊄': '\\not\\subset ', '⊅': '\\not\\supset ', '≢': '\\not\\equiv ', '≇': '\\not\\cong ', '∌': '\\not\\ni ', '∸': '\\mathbin{\\dot{-}}', 'ħ': '\\hbar ', 'ȷ': '\\jmath ', '–': '-', '—': '-', '∛': '\\sqrt[3]{}', '⁅': '[', '⁆': ']' });
// Accents on letters that have no precomposed form, and on any letter inside a formula.
const ACCENT = { '\u0300': 'grave', '\u0301': 'acute', '\u0302': 'hat', '\u0303': 'tilde', '\u0304': 'bar', '\u0306': 'breve', '\u0307': 'dot', '\u0308': 'ddot', '\u030a': 'mathring', '\u030c': 'check' };
const accented = (c) => {
  const [b, a, ...rest] = c.normalize('NFD'), base = /[a-zA-Z]/.test(b) ? b : symbol(b)?.trim();
  return a && !rest.length && base && ACCENT[a] ? `\\${ACCENT[a]}{${base}}` : undefined;
};
const SUP = '⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻⁼⁽⁾ⁿⁱ', SUB = '₀₁₂₃₄₅₆₇₈₉₊₋₌₍₎ₙᵢ', PLAIN = '0123456789+-=()ni';
const ALPHABETS = [[0x1d400, 'mathbf'], [0x1d434, 'mathit'], [0x1d468, 'boldsymbol'], [0x1d49c, 'mathcal'], [0x1d4d0, 'mathcal'], [0x1d504, 'mathfrak'], [0x1d538, 'mathbb'], [0x1d56c, 'mathfrak'], [0x1d5a0, 'mathsf'], [0x1d5d4, 'mathsf'], [0x1d608, 'mathsf'], [0x1d63c, 'mathsf'], [0x1d670, 'mathtt']];
const LETTERLIKE = { 'ℂ': 'mathbb', 'ℍ': 'mathbb', 'ℕ': 'mathbb', 'ℙ': 'mathbb', 'ℚ': 'mathbb', 'ℝ': 'mathbb', 'ℤ': 'mathbb', 'ℬ': 'mathcal', 'ℰ': 'mathcal', 'ℱ': 'mathcal', 'ℋ': 'mathcal', 'ℐ': 'mathcal', 'ℒ': 'mathcal', 'ℳ': 'mathcal', 'ℛ': 'mathcal', 'ℯ': 'mathcal', 'ℊ': 'mathcal', 'ℴ': 'mathcal', 'ℭ': 'mathfrak', 'ℌ': 'mathfrak', 'ℨ': 'mathfrak' };

/** The TeX for one Unicode math character, or undefined. */
function symbol(c) {
  if (SYMBOLS[c]) return SYMBOLS[c];
  if (SUP.includes(c)) return `^{${PLAIN[SUP.indexOf(c)]}}`;
  if (SUB.includes(c)) return `_{${PLAIN[SUB.indexOf(c)]}}`;
  const k = c.codePointAt(0), n = c.normalize('NFKC');
  if ((k >= 0x2b0 && k <= 0x2b8) || (k >= 0x2e1 && k <= 0x2e3) || (k >= 0x1d2c && k <= 0x1d61)) return n !== c && /^[a-zA-Z]$/.test(n) ? `^{${n}}` : undefined;
  if ((k >= 0x2090 && k <= 0x209c) || k === 0x2c7c || k === 0x1d62) return `_{${n}}`;
  if (k >= 0x2150 && k <= 0x215e) return `\\tfrac{${n.split('⁄')[0]}}{${n.split('⁄')[1]}}`;
  if (LETTERLIKE[c]) return `\\${LETTERLIKE[c]}{${n}}`;
  if (k >= 0x1d400 && k < 0x1d6a4) return `\\${ALPHABETS.findLast(([from]) => k >= from)[1]}{${n}}`;
  if (k >= 0x1d6a8 && k < 0x1d7ca) return `\\boldsymbol{${SYMBOLS[n] || n}}`;
  if (k >= 0x1d7ce && k <= 0x1d7ff) return `\\${['mathbf', 'mathbb', 'mathsf', 'mathsf', 'mathtt'][Math.floor((k - 0x1d7ce) / 10)]}{${n}}`;
}
// Characters that ordinary text keeps as they are.
const TEXTY = /[§¶©®†‡™…¥£ðı]/;

// A Greek word is text; a Greek letter on its own is a symbol.
const plain = (s) => s.normalize('NFC').split(/([\u0370-\u03ff\u1f00-\u1fff]{3,})/).map((p, i) => (i % 2 ? p : chars(p))).join('');
const chars = (s) => s.replace(/[0-9a-zA-Z\u0131\u0237\u0370-\u03ff\u2100-\u22ff\u{1d400}-\u{1d7ff}][\u0300-\u036f]|[\\{}$&#%_^~<>|“”‘’–—…\u00a0\u2009\u200b]|[^\x00-\x7f]/gu, (c) => {
  if (c in ESC) return ESC[c];
  if (c.length > 1 && /[\u0300-\u036f]$/.test(c)) return accented(c) ? `\\ensuremath{${accented(c)}}` : c;
  const m = !TEXTY.test(c) && (symbol(c) || (c > '\u1e00' && c < '\u2000' && accented(c)));
  return m ? `\\ensuremath{${m.trim()}}` : c;
});

// ---------- Formulas ----------

// Commands that reach outside the formula.
const UNSAFE = /\\(input|include|includeonly|openin|openout|read|readline|write|immediate|closeout|closein|catcode|csname|special|directlua|usepackage|RequirePackage|documentclass|shipout|endinput|loop|def|gdef|edef|xdef|let|futurelet|newcommand|renewcommand|providecommand|newenvironment|renewenvironment|pdf\w*|every\w+|output|jobname|scantokens|makeatletter|ExplSyntaxOn|verb|url|href|includegraphics)(?![a-zA-Z])|\^\^/;
// Names KaTeX knows and LaTeX does not, or reads differently.
const ALIAS = { R: '\\mathbb{R}', N: '\\mathbb{N}', Z: '\\mathbb{Z}', Complex: '\\mathbb{C}', cnums: '\\mathbb{C}', natnums: '\\mathbb{N}', reals: '\\mathbb{R}', Reals: '\\mathbb{R}', empty: '\\emptyset', exist: '\\exists', isin: '\\in', infin: '\\infty', sub: '\\subset', sube: '\\subseteq', supe: '\\supseteq', larr: '\\leftarrow', rarr: '\\rightarrow', harr: '\\leftrightarrow', lArr: '\\Leftarrow', rArr: '\\Rightarrow', hArr: '\\Leftrightarrow', lt: '<', gt: '>', lparen: '(', rparen: ')', plusmn: '\\pm', sdot: '\\cdot', bull: '\\bullet', lang: '\\langle', rang: '\\rangle', alef: '\\aleph', Bbb: '\\mathbb', argmin: '\\operatorname*{arg\\,min}', argmax: '\\operatorname*{arg\\,max}', notni: '\\not\\ni', mapsfrom: '\\leftarrowtail', ordinarycolon: ':', vcentcolon: '\\mathrel{:}', ratio: '\\mathrel{:}', colonequals: '\\coloneqq', equalscolon: '\\eqqcolon', mathellipsis: '\\ldots', Alpha: 'A', Beta: 'B', Epsilon: 'E', Zeta: 'Z', Eta: 'H', Iota: 'I', Kappa: 'K', Mu: 'M', Nu: 'N', Omicron: 'O', Rho: 'P', Tau: 'T', Chi: 'X', omicron: 'o', degree: '^\\circ', KaTeX: 'KaTeX', darr: '\\downarrow', uarr: '\\uparrow', thetasym: '\\vartheta', image: '\\Im', real: '\\Re', sect: '\\S', Dagger: '\\ddagger', weierp: '\\wp' };

// Removes color commands and keeps what they colored.
function uncolor(s) {
  for (let m; (COLOR.lastIndex = 0, m = COLOR.exec(s));) {
    const at = m.index + m[0].length;
    if (s[at] !== '{') { s = s.slice(0, m.index) + s.slice(at); continue; }
    let d = 0, end = at;
    for (; end < s.length; end++) {
      if (s[end] === '\\') { end++; continue; }
      if (s[end] === '{') d++;
      if (s[end] === '}' && --d === 0) break;
    }
    const inner = s.slice(at + 1, end), before = s.slice(0, m.index);
    // A group that is an argument, or that carries a script, keeps its braces.
    const keep = /(?:[_^]|\\[a-zA-Z]+\*?|\})\s*$/.test(before) || /^\s*[_^']/.test(s.slice(end + 1));
    const after = s.slice(end + 1);
    s = before + (keep ? `{${inner}}` : `${/\\[a-zA-Z]+$/.test(before) ? ' ' : ''}${inner}${/\\[a-zA-Z]+$/.test(inner) && /^[a-zA-Z]/.test(after) ? ' ' : ''}`) + after;
  }
  return s.trim();
}

function formula(src, colors, where) {
  let s = src.replace(/(^|[^\\])((?:\\\\)*)%.*$/gm, '$1$2').replace(/\s*\n\s*/g, ' ').trim();
  const bad = s.match(UNSAFE);
  if (bad) throw new Error(`${where}: the formula "${s.slice(0, 80)}" uses ${bad[0]}, which the PDF does not allow`);
  s = colors ? s.replace(COLOR, (_, c) => `\\textcolor{${c}}`) : uncolor(s);
  s = s.replace(/\\([a-zA-Z]+)/g, (all, n) => (Object.hasOwn(ALIAS, n) ? `${ALIAS[n]}${/[a-zA-Z]$/.test(ALIAS[n]) ? ' ' : ''}` : all));
  // Letters of other scripts go into text, where another font can set them.
  const other = (x) => (TEXTY.test(x) || !symbol(x) && !accented(x) ? x : symbol(x) ?? accented(x));
  return s.normalize('NFC').replace(/[0-9a-zA-Z\u0131\u0237\u0370-\u03ff\u2100-\u22ff\u{1d400}-\u{1d7ff}][\u0300-\u036f]/gu, (all) => accented(all) ?? all)
    .replace(/\\(?:text|text(?:rm|it|bf|sf|tt|up|normal)|mbox|hbox)\{[^{}]*\}|[^\x00-\x7f]+/gu, (c) => (c[0] === '\\' ? c.replace(/[^\x00-\x7f]/gu, (x) => (TEXTY.test(x) ? x : symbol(x) ?? x))
      : [...c].map(other).join('').replace(/[^\x00-\x7f]+/gu, '\\text{$&}')));
}

// Whether a formula from outside the proof can be set: no forbidden command and balanced braces.
function settable(m) {
  if (UNSAFE.test(m) || /\$/.test(m.replace(/\\tag\*?\{[^}]*\}/g, ''))) return false;
  let d = 0;
  for (const t of tokens(m)) { if (t === '{') d++; if (t === '}' && --d < 0) return false; }
  return d === 0;
}

/** Splits a formula into commands and single characters. */
export const tokens = (s) => s.match(/\\(?:begin|end)\{[^}]*\}|\\[a-zA-Z]+|\\\\\*?|\\[\s\S]|[^]/g) || [];

/** Calls f(token, index, depth) for each token; depth counts braces, \left..\right pairs and environments. */
export function walk(ts, f) {
  let d = 0;
  ts.forEach((t, i) => {
    if (t === '}' || t === '\\right' || t.startsWith('\\end{')) d--;
    f(t, i, d);
    if (t === '{' || t === '\\left' || t.startsWith('\\begin{')) d++;
  });
}

/** Cuts a formula at the top-level tokens that `at` picks. */
export function cut(s, at) {
  const ts = tokens(s), out = [[]];
  walk(ts, (t, i, d) => (d === 0 && at(t) ? out.push([]) : out.at(-1).push(t)));
  return out.map((p) => p.join(''));
}

// Long inline formulas may break after a comma or semicolon, and in a tight paragraph more freely.
function breakable(s, tight) {
  if (s.length < (tight ? 8 : 24)) return s;
  const ts = tokens(s);
  let out = '', soft = 0;
  walk(ts, (t, i, d) => {
    out += t;
    if (d > 0) return;
    if (/^(?:\(|\[|\\\{|\\langle)$/.test(t)) soft++;
    else if (/^(?:\)|\]|\\\}|\\rangle)$/.test(t)) soft = Math.max(0, soft - 1);
    else if (i < ts.length - 1 && ((t === ',' || t === ';') && (tight || !soft) || tight && (t === '/' || t === '\\mid' ))) out += '\\allowbreak ';
  });
  return out;
}

const ROWS = (t) => t === '\\\\' || t === '\\\\*';
export const rows = (s) => cut(s, ROWS).map((r, i) => (i ? r.replace(/^\s*\[\s*-?[\d.]+\s*[a-z]{2}\s*\]/, '') : r).trim()).filter(Boolean);
/** Joins rows of a gathered formula. */
export const gather = (rs) => `\\begin{gathered}${rs.join(' \\\\ ').replace(/\\\\ \[/g, '\\\\{}[')}\\end{gathered}`;
export const cells = (s) => cut(s, (t) => t === '&').map((c) => c.trim());

/** {name, body} when the whole formula is one environment. */
export function whole(s) {
  const m = s.match(/^\\begin\{(\w+\*?)\}([\s\S]*)\\end\{\1\}\s*([.,;]?)$/);
  if (!m) return null;
  let d = 0;
  for (const t of tokens(m[2])) {
    if (t.startsWith('\\begin{')) d++;
    if (t.startsWith('\\end{') && --d < 0) return null;
  }
  return { name: m[1], body: m[2].trim(), end: m[3] };
}

// KaTeX allows line breaks and display environments inside $$..$$.
function display(s) {
  s = s.replace(/\\(begin|end)\{(align|split|eqnarray|flalign)\*?\}/g, '\\$1{aligned}').replace(/\\(begin|end)\{(gather|multline)\*?\}/g, '\\$1{gathered}')
    .replace(/\\(begin|end)\{equation\*?\}/g, '').replace(/\\(begin|end)\{alignat\*?\}/g, '\\$1{alignedat}').replace(/\\(nonumber|notag)(?![a-zA-Z])/g, '').trim();
  const w = whole(s);
  if (w?.end && /^(aligned|gathered)$/.test(w.name)) return `\\begin{${w.name}}${w.body}${w.end}\\end{${w.name}}`;
  if (w) return s;
  const r = rows(s);
  if (r.length < 2) return r[0] ?? s;
  return r.some((x) => cells(x).length > 1) ? `\\begin{aligned}${r.join(' \\\\ ')}\\end{aligned}` : gather(r);
}

// The tags of a formula, each {all, tag}. A tag may hold braces.
function tagsOf(s) {
  const out = [];
  for (const m of s.matchAll(/\\tag\*?\s*\{/g)) {
    let d = 1, i = m.index + m[0].length;
    for (; i < s.length && d; i++) { if (s[i] === '\\') i++; else if (s[i] === '{') d++; else if (s[i] === '}') d--; }
    if (!d) out.push({ all: s.slice(m.index, i), tag: s.slice(m.index + m[0].length, i - 1).trim() });
  }
  return out;
}

// ---------- Cross references ----------

const NUMS = '\\d+(?:(?:,\\s*|,?\\s+(?:and|or|to|through)\\s+|\\s*[–-]\\s*)\\d+)*';
const REF = new RegExp(`\\b(Theorems?|Lemmas?|Definitions?|Parts?)\\s+(${NUMS})(?!\\d|\\.\\d|\\(\\d|[a-zA-Z])`, 'g');
const kindOf = (w) => w.replace(/s$/, '');
// "Lemma 3 of Smith", "his Lemma 3", "Smith's Lemma 3" and "(2020), 12–20, Lemma 3" point into other work.
const outside = (before, after) => /(?:['’]s|\b(?:his|her|their)|\d[)\]]?[,:]|(?:Theorems?|Propositions?|Corollar(?:y|ies)|Conjectures?|Sections?|Remarks?) [\d.]+,? and|\b[A-Z]\p{Ll}+,)\s*$/u.test(before) && !/\b(?:Then|Thus|Hence|Now|Here|Indeed|Also|First|Finally|Next|Therefore|Otherwise|Instead|Moreover|Similarly|Again|So|But|And|However|Conversely|Concretely|Specifically|Formally|Together|Second|Third|Lastly|Further|Furthermore|Alternatively|Equivalently|Consequently|Accordingly|Afterwards|Afterward|Meanwhile|Later|Recall|Notably|Briefly|Informally|Intuitively|Essentially|Overall),\s*$/.test(before)
  || /^\s*(?:\([^)]*\)\s*)?(?:of|in|from)\s+(?:\[|[A-Z]|the (?:source|paper|survey|book|preprint|thesis|article|note|original|same|cited)|their|his|her|that (?:paper|source|work)|this (?:paper|source)|van |de |von |di )/.test(after);

// ---------- The document ----------

const enc = (c) => encodeURIComponent(c.toWellFormed()).replace(/%/g, '\\%');
const href = (u) => u.replace(/[^\x21-\x7e]|[\\{}%#]/gu, (c) => (c === '%' || c === '#' ? `\\${c}` : enc(c)));
const bare = (u) => u.replace(/[^\x21-\x7e]|[{}\\]/gu, (c) => encodeURIComponent(c.toWellFormed()));
const opt = (s) => (s ? `[{${s}}]` : '');
// Lets a long address, path or hash break across lines.
const wrappable = (w) => w.replace(/(\/|-|\\_|\.|:|=|\\&|\?|\\#)(?=[^/])/g, '$1\\allowbreak{}').replace(/(?<![\\0-9a-zA-Z])[0-9a-zA-Z]{24,}/g, (x) => x.replace(/(.{12})(?=.)/g, '$1\\allowbreak{}'));
const stop = (s) => (/[.?!]\}*$/.test(s) ? s : `${s}.`);

function tree(ts) {
  const root = { kids: [] }, stack = [root];
  for (const t of ts) {
    const top = stack.at(-1);
    if (t.nesting === 1) { const n = { t, type: t.type.replace(/_open$/, ''), kids: [] }; top.kids.push(n); stack.push(n); }
    else if (t.nesting === -1) stack.pop();
    else top.kids.push({ t, type: t.type, kids: t.children ? tree(t.children) : [] });
  }
  return root.kids;
}

function parse(source, where) {
  const [lead, ...chunks] = source.split(/^### /m);
  const split = (c) => { const i = c.includes('\n') ? c.indexOf('\n') : c.length; return [c.slice(0, i).trim(), c.slice(i + 1)]; };
  const counts = {};
  const blocks = chunks.map((c) => {
    const [head, rest] = split(c);
    const [kind, name = ''] = head.split('|').map((s) => s.trim());
    if (kind !== 'Part' && kind !== 'Conclusion' && !KINDS.includes(kind)) throw new Error(`${where}: unknown block "### ${head}"`);
    const n = (counts[kind] = (counts[kind] || 0) + 1);
    if (kind === 'Part' || kind === 'Conclusion') return { kind, name, n, text: rest, proofs: [] };
    const [text, ...proofs] = rest.split(/^#### /m);
    return { kind, name, n, text, proofs: proofs.map((p) => { const [label, body] = split(p); return { label, body }; }) };
  });
  return { lead, blocks, counts };
}

const prose = (s) => s.replace(DISPLAY, ' ').replace(INLINE, 'M').replace(/\]\([^)]*\)/g, ']');
const esc = (s) => s.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');

/** The equations of a proof that its text refers to. Only those keep their numbers. */
function equations(source, pre) {
  const set = (m) => formula(m, false, 'conversion');
  if (!source.includes('\\tag')) return { label: () => '', refs: (s) => s, inner: () => '' };
  const tags = [...new Set([...source.matchAll(DISPLAY)].flatMap((m) => tagsOf(set(m[1])).map((t) => t.tag)))].filter(Boolean);
  if (!tags.length) return { label: () => '', refs: (s) => s, inner: (m) => m };
  const simple = tags.filter((t) => /^[\w.'*-]+$/.test(t));
  const alt = [...simple].sort((a, b) => b.length - a.length).map(esc).join('|');
  const re = () => new RegExp(`(?<![\\w)\\]/.-])\\((${alt})\\)`, 'g');
  const words = prose(source), cited = new Set();
  if (simple.length) {
    for (const m of words.matchAll(re())) cited.add(m[1]);
    // "(2.1)–(2.4)" refers to the equations between as well.
    for (const m of words.matchAll(new RegExp(`\\((${alt})\\)\\s*(?:[–—]|-{1,3}|to|through)\\s*\\((${alt})\\)`, 'g'))) {
      const a = tags.indexOf(m[1]), b = tags.indexOf(m[2]);
      if (b > a) for (const t of tags.slice(a, b)) cited.add(t);
    }
    for (const m of words.matchAll(new RegExp(`\\b([Ee]quations?|[Ee]qs?\\.|[Ii]nequalit(?:y|ies)|[Ii]dentit(?:y|ies))\\s+(${alt})(?![\\w]|\\.\\d)`, 'g'))) if (/^eq/i.test(m[1]) || m[2].includes('.')) cited.add(m[2]);
  }
  // A reference written as a formula: $(2.1)$, $(\ast)$.
  const core = (t) => t.replace(/^\$(.*)\$/, '$1').replace(/\s+/g, '');
  const byCore = new Map(tags.map((t) => [`(${core(t)})`, t]));
  const inner = (m) => byCore.get(m.replace(/\s+/g, ''));
  for (const m of source.replace(DISPLAY, ' ').matchAll(INLINE)) if (/^\s*\(/.test(m[1]) && inner(set(m[1]))) cited.add(inner(set(m[1])));
  const label = (t) => (cited.has(t) ? `eq:${pre}${tags.indexOf(t) + 1}` : '');
  return { label, inner, refs: (s) => (simple.length ? s.replace(re(), (all, t) => (label(t) ? `\\eqref{${label(t)}}` : all)) : s) };
}

/**
 * doc: { id, title, short, url, credit, parts: [{ id, heading, source }], works, front: { authors, msc, note, abstract, references } }.
 * link(id) gives the address of another proof. fit(formula, { numbered, depth, qed, narrow }) gives a formula that fits the line.
 * loose holds the numbers of paragraphs to set with looser spacing.
 */
export function latex(doc, { link = () => '', fit = (f) => f, loose = new Set() } = {}) {
  const where = 'conversion';
  const many = doc.parts.length > 1;
  const used = new Set();
  let colored = false, para = 0;
  // LaTeX settled before the Markdown is read: citations and rewritten references.
  const marks = [];
  const mark = (t) => `MARKX${marks.push(t) - 1}X`;
  const inside = new Set(many ? doc.parts.map((p) => p.id) : []);

  function writer(ctx) {
    const store = [];
    const hold = (m, big) => `MATHX${store.push({ m: formula(m, ctx.colors, where), big }) - 1}X`;
    const protect = (s, flat) => s.replace(/MATHX/g, 'MATH X').replace(DISPLAY, (all, m, at, src) => {
      if (flat) return hold(m, false);
      // Keep the formula in its paragraph unless a blank line sets it apart.
      const pre = src.slice(0, at), post = src.slice(at + all.length);
      const gap = (g) => (/\n[ \t]*\n/.test(g) ? '\n\n' : '\n');
      return `${gap(pre.match(/\s*$/)[0])}${hold(m, true)}${gap(post.match(/^\s*/)[0])}`;
    }).replace(INLINE, (_, m) => hold(m, false));

    const refs = (s) => {
      if (!ctx.ref) return s;
      s = s.replace(REF, (all, word, nums, at) => {
        const kind = kindOf(word), ns = nums.match(/\d+/g);
        if (!ns.every((n) => ctx.ref(kind, +n)) || outside(s.slice(Math.max(0, at - 60), at), s.slice(at + all.length, at + all.length + 40))) return all;
        const w = kind === 'Part' ? word.replace('Part', 'Section') : word;
        return `${w}~${nums.replace(/\d+/g, (n) => `\\ref{${ctx.ref(kind, +n)}}`)}`;
      });
      return ctx.eqs.refs(s);
    };
    const upright = (s) => s.replace(/\((?:[ivx]+|[a-z]|\d+)\)|\b(?:1[6-9]|20)\d\d\b/g, (m) => `\\textup{${m}}`);
    const text = (s, o) => {
      if (/\$/.test(s) && !o.lenient) throw new Error(`${where}: unmatched "$" in "${s.slice(0, 80)}"`);
      return s.split(/(M(?:ATH|ARK)X\d+X)/).map((p, i) => {
        if (i % 2 && p[2] === 'R') return marks[+p.slice(5, -1)] ?? p;
        if (i % 2) {
          const { m } = store[+p.slice(5, -1)], to = !o.nolink && ctx.eqs && ctx.eqs.label(ctx.eqs.inner(m));
          return to ? `\\eqref{${to}}` : `$${breakable(m, o.tight)}$`;
        }
        let t = plain(p);
        if (o.tight) t = t.replace(/\S{30,}/g, wrappable);
        if (o.italic) t = upright(t);
        return o.nolink ? t : refs(t);
      }).join('');
    };

    const target = (u) => {
      if (!u.startsWith('#')) return /^https?:/.test(u) ? { url: u } : null;
      const id = u.slice(1);
      if (inside.has(id)) return { to: `part:${id}` };
      const url = link(id);
      return url && /^https?:/.test(url) ? { url } : null;
    };
    const anchor = (u, body) => {
      const t = target(u);
      return !t ? body : t.to ? `\\hyperref[${t.to}]{${body}}` : `\\href{${href(t.url)}}{${body}}`;
    };

    const inline = (nodes, o = {}) => nodes.map((n) => {
      switch (n.type) {
        case 'text': return text(n.t.content, o);
        case 'softbreak': return '\n';
        case 'hardbreak': return '\\newline ';
        case 'em': return `\\emph{${inline(n.kids, { ...o, italic: false })}}`;
        case 'strong': return `\\textbf{${inline(n.kids, o)}}`;
        case 's': return inline(n.kids, o);
        case 'code_inline': return `\\texttt{${o.tight ? wrappable(plain(n.t.content)) : plain(n.t.content).replace(/\\_/g, '\\_\\allowbreak{}')}}`;
        case 'link': {
          const u = n.t.attrGet('href') || '', a = anchor(u, inline(n.kids, { ...o, nolink: true })), c = o.cite && cite(u);
          return c ? `${a}~\\cite{${c}}` : a;
        }
        case 'image': return anchor(n.t.attrGet('src') || '', plain(n.t.content || 'image'));
        default: throw new Error(`${where}: cannot set "${n.type}" in LaTeX`);
      }
    }).join('');

    const line = (s, o = {}) => inline(tree(md.parseInline(protect(String(s).trim(), true), {}))[0]?.kids || [], o);
    // Headings also need a form without formulas for the PDF's bookmarks.
    const heading = (s) => {
      const h = line(s, { nolink: true });
      return /[$\\]/.test(h) ? `\\texorpdfstring{${h}}{${plain(String(s).replace(/\$([^$]*)\$/g, (_, m) => m.replace(/\\[a-zA-Z]+|[{}]/g, '')).replace(/[*`]/g, ''))}}` : h;
    };

    const big = (n) => n.type === 'text' && /^MATHX\d+X$/.test(n.t.content.trim()) && store[+n.t.content.trim().slice(5, -1)].big;
    const eq = (n, o, qed) => {
      const { m } = store[+n.t.content.trim().slice(5, -1)];
      const all = tagsOf(m), tags = all.map((t) => t.tag).filter((t) => ctx.eqs?.label(t));
      const body = display(all.reduce((s, t) => s.replace(t.all, ''), m).trim());
      const num = tags.length > 0;
      const f = fit(body, { numbered: num, depth: o.depth || 0, qed, narrow: Boolean(o.narrow) }).replace(/^(\\begin\{(?:aligned|gathered)\})\s*\[/, '$1\\relax[');
      // A tag used twice keeps its number both times; references lead to the first.
      const labels = tags.filter((t) => !ctx.seen.has(t)).map((t) => `\\label{${ctx.eqs.label(t)}}`).join('');
      const tag = `\\tag{${tags.join(', ')}}${labels}`;
      for (const t of tags) ctx.seen.add(t);
      return num ? `\\begin{equation}\n${f}${qed ? ' \\qedhere' : ''}${tag}\n\\end{equation}` : `\\[\n${f}${qed ? ' \\qedhere' : ''}\n\\]`;
    };

    // A paragraph, with its displays set in place.
    const paragraph = (nodes, o, qed) => {
      let out = '', run = [];
      const flush = () => { if (run.length) out += inline(run, o); run = []; };
      nodes.forEach((n, i) => {
        if (!big(n)) { run.push(n); return; }
        flush();
        out = `${out.trimEnd()}\n${eq(n, o, qed && nodes.slice(i + 1).every((x) => x.type === 'softbreak'))}\n`;
      });
      flush();
      return out.trim();
    };

    const LABEL = /^\(((?:[ivx]{1,5})|[a-zA-Z]|\d{1,2})\)\s*/;
    const labelOf = (item) => {
      const k = item.kids[0]?.kids[0]?.kids;
      if (!k?.length) return null;
      if (k[0].type === 'text' && LABEL.test(k[0].t.content)) return { label: k[0].t.content.match(LABEL)[1], strip: () => { k[0].t.content = k[0].t.content.replace(LABEL, ''); } };
      const inner = (k[0].type === 'strong' || k[0].type === 'em') && k[0].kids.length === 1 && k[0].kids[0].t.content.match(/^\(((?:[ivx]{1,5})|[a-zA-Z]|\d{1,2})\)$/);
      return inner ? { label: inner[1], strip: () => { k.shift(); } } : null;
    };

    const list = (n, o, qed) => {
      const ordered = n.type === 'ordered_list';
      const labels = ordered ? [] : n.kids.map(labelOf);
      const own = labels.length && labels.every(Boolean);
      const kind = ordered || own ? 'enumerate' : 'itemize';
      const start = ordered ? +(n.t.attrGet('start') || 1) : 1;
      const inner = { ...o, depth: (o.depth || 0) + 1, lead: false };
      const items = n.kids.map((item, i) => {
        if (own) labels[i].strip();
        const body = blocks(item.kids, inner, qed && i === n.kids.length - 1);
        return `\\item${own ? `[(${labels[i].label})]` : ''} ${body.startsWith('[') ? '{}' : ''}${body}`;
      });
      const counter = ['enumi', 'enumii', 'enumiii', 'enumiv'][o.depth || 0];
      return `\\begin{${kind}}${start > 1 && counter ? `\\setcounter{${counter}}{${start - 1}}` : ''}\n${items.join('\n')}\n\\end{${kind}}`;
    };

    const table = (n, o) => {
      const trs = n.kids.flatMap((g) => g.kids);
      const cellsOf = (opt) => trs.map((r) => r.kids.map((c) => inline(c.kids[0]?.kids || [], opt)));
      let grid = cellsOf(o);
      // Wide tables wrap inside their columns, each sized by its longest cell.
      const size = (s) => s.replace(/\\[a-zA-Z]+|[{}$]/g, '').length;
      const wide = grid[0].map((_, i) => Math.max(...grid.map((r) => size(r[i] || ''))));
      const room = 84 - 3 * wide.length - 5 * (o.depth || 0), wrap = wide.reduce((a, b) => a + b, 0) > room;
      if (wrap) grid = cellsOf({ ...o, tight: true });
      const share = wide.map((w) => Math.sqrt(Math.max(w, 6))), total = share.reduce((a, b) => a + b, 0);
      const spec = trs[0].kids.map((c, i) => (wrap ? `p{${((share[i] / total) * Math.max(0.3, 0.98 - 0.04 * wide.length)).toFixed(3)}\\linewidth}` : { center: 'c', right: 'r' }[c.t.attrGet('style')?.match(/text-align:(\w+)/)?.[1]] || 'l')).join('');
      const row = (r) => `${r.map((c) => (wrap ? `\\raggedright ${c}` : c)).join(' & ')} ${wrap ? '\\tabularnewline' : '\\\\'}`;
      return `\\begin{center}${wrap ? '\\small' : ''}\n\\begin{tabular}{${spec}}\n\\hline\n${row(grid[0])}\n\\hline\n${grid.slice(1).map(row).join('\n')}\n\\hline\n\\end{tabular}\n\\end{center}`;
    };

    function blocks(nodes, o = {}, qed = false) {
      const out = [];
      nodes.forEach((n, i) => {
        const last = qed && i === nodes.length - 1;
        const first = o.lead && i === 0;
        const lead = first ? '\\leavevmode\n' : '';
        switch (n.type) {
          case 'paragraph': {
            const kids = n.kids[0]?.kids || [];
            const id = para++;
            const tight = loose.has(id);
            let p = paragraph(kids, { ...o, tight }, last);
            if (first && kids[0] && big(kids[0])) p = `\\leavevmode\n${p}`;
            if (tight) p = `\\begingroup\\sloppy\\setlength{\\emergencystretch}{\\hsize}${p}${last && !p.includes('\\qedhere') ? '\\qedhere' : ''}\\par\\endgroup`;
            // A formula set apart still belongs to the sentence before it.
            const alone = kids.length === 1 && big(kids[0]);
            const prev = out.length && nodes[i - 1].type === 'paragraph';
            const goesOn = prev && nodes[i - 1].kids[0]?.kids.length === 1 && big(nodes[i - 1].kids[0].kids[0]) && /^[a-z]/.test(p);
            out.push(`${(alone && prev) || goesOn ? '\u0001' : ''}%p${id}\n${p}`);
            return;
          }
          case 'bullet_list': case 'ordered_list': out.push(lead + list(n, { ...o, cite: false }, last)); return;
          case 'blockquote': out.push(`${lead}\\begin{quote}\n${blocks(n.kids, { ...o, depth: (o.depth || 0) + 1, lead: false })}\n\\end{quote}`); return;
          case 'heading': out.push(`${lead}\\textit{${stop(inline(n.kids[0]?.kids || [], o))}}`); return;
          case 'table': out.push(lead + table(n, o)); return;
          case 'fence': case 'code_block': out.push(`${lead}\\begin{quote}\\ttfamily\\raggedright\\small\n${n.t.content.trimEnd().split('\n').map((l) => plain(l).replace(/ /g, '\\ ')).join('\\newline\n')}\n\\end{quote}`); return;
          case 'hr': return;
          default: throw new Error(`${where}: cannot set "${n.type}" in LaTeX`);
        }
      });
      return out.join('\n\n').replace(/\n\n\u0001/g, '\n');
    }
    return { line, heading, anchor, blocks: (s, o, qed) => blocks(tree(md.parse(protect(s), {})), o, qed) };
  }

  const proof = (w, label, body, cite) => {
    const head = !label || label === 'Proof' ? '' : opt(w.line(label.replace(/\.$/, '')));
    return `\\begin{proof}${head}\n${w.blocks(body, { lead: true, cite }, true)}\n\\end{proof}`;
  };

  const w = writer({ colors: false });
  const about = doc.front || {};
  const { works, at } = extend(doc.works || [], about.abstract ? about.references : {});
  const citeOne = (ks, loc) => `\\cite${loc ? `[{${w.line(loc, { lenient: true, nolink: true })}}]` : ''}{${[...new Set(ks)].sort((x, y) => x.slice(1) - y.slice(1)).join(',')}}`;
  const citeMark = (ks, loc) => mark(typeof ks[0] === 'string' ? citeOne(ks, loc) : ks.map((g) => citeOne(g.ks, g.loc)).join(', '));
  const { text: refs, cite, keys } = bibliography(works, w, at, citeMark);
  const listed = works.map((r, i) => ({ ...r, key: keys[i] }));
  const fresh = (s) => s.replace(/MARKX/g, 'MARK X');
  const cited = (s) => (listed.length ? mentions(s, listed, { mark: citeMark, cite }) : s);

  const parsed = doc.parts.map((part) => parse(part.source, where));
  const pre = (k) => (many ? `${k + 1}:` : '');
  const label = (k, kind, n) => `${env(kind)}:${pre(k)}${n}`;
  const moved = doc.parts.map((part, k) => renumber(cited(fresh(part.source)), parsed[k].blocks, { mark, label: (kind, n) => label(k, kind, n) }));
  // The parts of one document number their statements the same way.
  const shared = moved.every((m) => m.source !== undefined);
  const numbered = (kind) => (shared ? kind === 'Part' || SHARED.includes(kind) : CITED.includes(kind) || ['Theorem', 'Corollary'].includes(kind) && parsed.some((p) => p.counts[kind] > 1));
  const body = doc.parts.map((part, k) => {
    const { lead, blocks, counts } = parse(shared ? moved[k].source : cited(fresh(part.source)), where);
    // "Theorem 2" in the text means our own only when a proof is headed that way.
    const cites = numbered('Theorem') && blocks.some((b) => b.kind === 'Conclusion' && /\bTheorem \d/.test(b.name));
    const words = prose(part.source);
    const colors = Object.keys(INK).some((c) => new RegExp(`\\${c}(?![a-zA-Z])`).test(part.source) && new RegExp(`\\b${c}\\b`).test(words));
    colored ||= colors;
    const w = writer({
      colors, seen: new Set(), eqs: equations(part.source, pre(k)),
      ref: (kind, n) => (n >= 1 && n <= (counts[kind] || 0) && (kind === 'Part' || !shared && (CITED.includes(kind) || kind === 'Theorem' && cites)) ? label(k, kind, n) : ''),
    });
    const theorems = blocks.filter((b) => b.kind === 'Theorem');
    const named = (s) => {
      const key = (x) => x.toLowerCase().replace(/^(?:the|an?)\s+/, '').trim();
      return theorems.find((t) => t.name && key(t.name) === key(s));
    };
    const conclusion = (b, i) => {
      const of = (t) => (numbered('Theorem') ? `Proof of Theorem~\\ref{${label(k, 'Theorem', t.n)}}` : 'Proof of the Theorem');
      if (!b.name) {
        const t = theorems.length === 1 ? theorems[0] : blocks.slice(0, i).findLast((x) => x.kind === 'Theorem');
        return t ? of(t) : 'Proof';
      }
      const ord = b.name.match(/^Proof of the (first|second|third|fourth|fifth) theorem$/i) || b.name.match(/^Proof of the ()theorem$/i);
      if (ord) {
        const t = ord[1] ? theorems[['first', 'second', 'third', 'fourth', 'fifth'].indexOf(ord[1].toLowerCase())] : theorems.length === 1 && theorems[0];
        if (t) return of(t);
      }
      const m = b.name.match(/^Proof (?:of|for) (.+)$/i);
      const t = named(m ? m[1] : b.name);
      if (t) return of(t);
      if (/^Parts? \(/i.test(b.name)) return w.line(`Proof of ${b.name[0].toLowerCase()}${b.name.slice(1)}`);
      return w.line(b.name.replace(/\.$/, ''));
    };

    const out = [];
    if (many) {
      out.push(`\\part{${w.heading(part.heading)}}\\label{part:${part.id}}`);
      out.push(['section', ...(shared ? ['statement'] : KINDS.filter(numbered).map(env))].map((c) => `\\setcounter{${c}}{0}`).join(''));
    }
    if (lead.trim()) out.push(w.blocks(lead, { cite: true }));
    blocks.forEach((b, i) => {
      if (b.kind === 'Part') {
        out.push(`\\section{${w.heading(b.name)}}\\label{${label(k, 'Part', b.n)}}${b.text.trim() ? `\n${w.blocks(b.text, { cite: true })}` : ''}`);
      } else if (b.kind === 'Conclusion') {
        if (b.text.trim()) out.push(`\\begin{proof}${opt(conclusion(b, i))}\n${w.blocks(b.text, { lead: true, cite: true }, true)}\n\\end{proof}`);
        else if (b.name) out.push(`\\subsection*{${w.heading(b.name)}}`);
      } else {
        used.add(b.kind);
        const e = env(b.kind);
        out.push(`\\begin{${e}}${opt(b.name && w.line(b.name))}${numbered(b.kind) ? `\\label{${label(k, b.kind, b.n)}}` : ''}\n${w.blocks(b.text, { lead: true, cite: b.kind !== 'Remark', italic: STYLES.plain.includes(b.kind) })}\n\\end{${e}}`);
        for (const p of b.proofs) out.push(proof(w, p.label, p.body, b.kind !== 'Remark'));
      }
    });
    return out.join('\n\n');
  });

  const front = [];
  if (doc.credit) {
    used.add('Remark');
    front.push(`\\begin{remark}[Earlier work]\n${w.blocks(doc.credit, { lead: true })}\n\\end{remark}`);
  }

  const kinds = many ? new Set(KINDS.filter((k) => used.has(k) || numbered(k))) : used;
  const decls = Object.entries(STYLES).map(([style, ks]) => {
    const d = ks.filter((k) => kinds.has(k)).map((k) => `\\newtheorem${numbered(k) ? '' : '*'}{${env(k)}}${shared && numbered(k) ? '[statement]' : ''}{${k}}`);
    return d.length ? [`\\theoremstyle{${style}}`, ...d].join('\n') : '';
  }).filter(Boolean);
  if (shared && [...kinds].some(numbered)) decls.unshift('\\newcounter{statement}');

  const all = [...front, ...body, refs].join('\n\n');
  const title = plain(doc.title);
  let short = doc.short && doc.short !== doc.title && doc.title.length > 60 ? doc.short : doc.title;
  if (short.length > 72) short = `${short.slice(0, 70).replace(/[\s,;:]+\S*$/, '')}…`;
  const top = [`\\title${short !== doc.title ? opt(plain(short)) : ''}{${balance(doc.title).map(plain).join(' \\\\ ')}}`];
  const authors = about.authors || [];
  for (const a of authors) top.push(`\\author{${plain(a)}}`);
  if (/^https?:/.test(doc.url || '')) {
    const u = bare(doc.url), shown = u.length > 90 ? u.replace(/([/-])(?=[^/])/g, '$1\\allowbreak{}') : u;
    top.push(`\\urladdr{${shown.replace(/%/g, '\\%')}}`);
  }
  if (about.note) top.push(`\\thanks{${stop(w.line(about.note, { lenient: true, nolink: true }))}}`);
  if (about.msc?.length) top.push(`\\subjclass[2020]{${about.msc.map(plain).join(', ')}}`);
  if (about.abstract) {
    // Formulas that LaTeX cannot take stay as written.
    const safe = (s) => s.replace(DISPLAY, (x, m) => (settable(m) ? x : `\`${m.replace(/[`\n]+/g, ' ').trim()}\``)).replace(INLINE, (x, m) => (settable(m) ? x : `\`${m.replace(/`/g, "'")}\``));
    const plainText = safe(fresh(about.abstract));
    const text = Object.keys(at).length ? brackets(plainText, (l) => (Object.hasOwn(at, l) ? keys[at[l]] : ''), citeMark) : cited(plainText);
    top.push(`\\begin{abstract}\n${w.blocks(text, { lenient: true, narrow: true })}\n\\end{abstract}`);
  }

  return [
    '\\documentclass[11pt]{amsart}',
    packages(`${top.join(' ')}${all}`),
    colored ? `\\usepackage{color}\n${Object.entries(INK).map(([c, v]) => `\\definecolor{${c}}{RGB}{${v}}`).join('\n')}` : '',
    '\\usepackage{upref}',
    `\\usepackage[hidelinks]{hyperref}\n\\hypersetup{pdftitle={${title}}${authors.length ? `,pdfauthor={${plain(authors.join(', '))}}` : ''}}`,
    ...decls,
    '\\setlength{\\emergencystretch}{3em}',
    '\\begin{document}',
    ...top,
    '\\maketitle',
    '',
    all,
    '',
    '\\end{document}',
    '',
  ].filter((s, i, a) => s || i > a.indexOf('\\maketitle')).join('\n');
}

const TOOLS = /\\(coloneqq|eqqcolon|Coloneqq|Eqqcolon|coloneq|eqcolon|Coloneq|Eqcolon|dblcolon|colonapprox|colonsim|Colonapprox|Colonsim|vcentcolon|mathclap|mathllap|mathrlap|clap|prescript|xleftrightarrow|xrightharpoon\w+|xleftharpoon\w+|xrightleftharpoons|xmapsto|xlongequal|xrightarrow|xLeftarrow|xRightarrow|xLeftrightarrow|xhookrightarrow|xhookleftarrow|underbracket|overbracket|Aboxed|smashoperator|shortintertext|DeclarePairedDelimiter|ceil|floor|abs)(?![a-zA-Z])|\\begin\{(?:dcases|rcases|drcases|bsmallmatrix|psmallmatrix|Bsmallmatrix|vsmallmatrix|Vsmallmatrix|smallmatrix\*|[pbBvV]?matrix\*|cases\*|multlined|lgathered|rgathered|cramped)\}/;
// Letters beyond Western European accents need the T1 encoding, set in Latin Modern, the same design as Computer Modern.
// One-inch margins, the measure most arXiv preprints use.
export const packages = (s) => ['[letterpaper,margin=1in]{geometry', /[^\x00-\xff]|[«»Þþ]/.test(s) && '[T1]{fontenc}\n\\usepackage{lmodern', 'amssymb', TOOLS.test(s) && 'mathtools', /\\mathscr/.test(s) && 'mathrsfs', /\\bm\{/.test(s) && 'bm', /\\resizebox/.test(s) && 'graphicx']
  .filter(Boolean).map((p) => `\\usepackage${p[0] === '[' ? p : `{${p}`}}`).join('\n');

// Breaks a long title into lines of similar length. A line of the title holds about 56 capitals.
function balance(t) {
  const words = t.split(' ');
  const lay = (cap) => words.reduce((out, w) => {
    if (out.length && out.at(-1).length + 1 + w.length <= cap) out[out.length - 1] += ` ${w}`;
    else out.push(w);
    return out;
  }, []);
  const n = lay(56).length;
  let cap = Math.ceil(t.length / n);
  while (lay(cap).length > n) cap++;
  return lay(cap);
}

// ---------- References, in the form of amsplain.bst ----------

const fold = (s) => s.normalize('NFD').replace(/[\u0300-\u036f]/g, '').toLowerCase();
function byline(authors, more, set) {
  const l = authors.map((a) => set(a).replace(/^((?:(?:\p{Lu}\p{Ll}?\.|\p{Lu}\.)-?)+)\s+/u, '$1~'));
  if (more) return `${l.join(', ')}${l.length > 1 ? ',' : ''} et~al.`;
  if (l.length < 3) return l.join(' and ');
  return `${l.slice(0, -1).join(', ')}, and ${l.at(-1)}`;
}

// A printed address that may break after its separators.
const address = (u) => `\\href{${href(u)}}{\\texttt{${plain(u).replace(/(\/|-|\.|\\_|:|=|\\&|\?|\\#)(?=[^/])/g, '$1\\allowbreak{}')}}}`;

function bibliography(works, w, at = {}, mark) {
  const keys = new Map(), cite = (u) => keys.get(workKey(u)), ids = [];
  if (!works.length) return { text: '', cite, keys: ids };
  // An entry that points at another entry of the list.
  const set = (s) => w.line(Object.keys(at).length ? brackets(s, (l) => (Object.hasOwn(at, l) ? ids[at[l]] : ''), mark) : s, { lenient: true, nolink: true });
  const sorted = works.map((r, i) => ({ r, i, who: r.authors?.length ? `${fold(r.sort || r.authors[0].replace(/^the\s+/i, ''))}${r.more ? ' ~' : ''}` : fold(r.title || r.raw || '') }))
    .sort((a, b) => a.who.localeCompare(b.who, 'en') || String(a.r.year || '').localeCompare(String(b.r.year || '')) || fold(a.r.title || '').localeCompare(fold(b.r.title || ''), 'en') || a.i - b.i);
  sorted.forEach(({ r, i: n }, i) => {
    ids[n] = `r${i + 1}`;
    for (const k of [r.url && workKey(r.url), r.arxiv && `arxiv:${r.arxiv.replace(/v\d+$/, '')}`, ...(r.keys || [])]) if (k && !keys.has(k)) keys.set(k, ids[n]);
  });
  let before = '';
  const items = sorted.map(({ r }, i) => {
    const key = `\\bibitem{r${i + 1}}\n`;
    if (!r.title) { before = ''; return key + stop(set(r.raw || r.url || '')); }
    const same = r.authors.length ? `${r.authors.join(';')}${r.more ? '+' : ''}` : '';
    const who = same && same === before ? '\\bysame' : byline(r.authors, r.more, set);
    before = same;
    const title = `\\emph{${r.url && /^https?:/.test(r.url) ? w.anchor(r.url, set(r.title)) : set(r.title)}}`;
    const arxiv = r.arxiv ? w.anchor(`https://arxiv.org/abs/${r.arxiv}`, `arXiv:${plain(r.arxiv)}`) : '';
    const web = !arxiv && r.url && /^https?:/.test(r.url) ? address(r.url) : '';
    const venue = (r.venue || '').trim();
    const year = r.year ? String(r.year) : '';
    let tail;
    const art = venue.match(/^([^;]+?),?\s+(\d{1,4}[A-Za-z]?)(?:\s*\(([\w–-]+)\))?\s+\((\d{4})\),?\s*(.*)$/);
    const dated = venue.match(/^(.+?)\s+\((\d{4})\)(?:,\s*(.+))?$/);
    if (art) {
      const [, journal, vol, no, y, pages] = art;
      tail = [`${set(journal)} \\textbf{${vol}} (${y})`, no && `no.~${plain(no)}`, pages && set(pages).replace(/^no\. /, 'no.~'), arxiv];
    } else if (dated && dated[3]) {
      tail = [`${set(dated[1])} (${dated[2]})`, set(dated[3]), arxiv];
    } else if (dated) {
      tail = [set(dated[1]), arxiv || web, dated[2]];
    } else if (venue) {
      tail = [set(venue), year && !venue.includes(year) ? year : '', arxiv || web];
    } else {
      tail = [arxiv || web, year];
    }
    return key + stop([who, title, ...tail].filter(Boolean).join(', '));
  });
  return { text: `\\begin{thebibliography}{${'9'.repeat(String(items.length).length)}}\n\\sloppy\n\n${items.join('\n\n')}\n\n\\end{thebibliography}`, cite, keys: ids };
}
