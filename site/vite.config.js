import crypto from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';
import { defineConfig } from 'vite';
import { textFaces } from './scripts/fonts.mjs';
import { buildPage } from './scripts/page.mjs';
import { engine, printAll } from './scripts/pdf.mjs';
import { esc } from './src/markup.js';

const dir = path.resolve('proofs');
const scenes = path.resolve('animations');
const style = path.resolve('src/style.css');
const checks = path.resolve('checks');
const TYPES = { json: 'application/json', woff2: 'font/woff2' };

// Runs before the first paint, so a link to the other section or to one proof does not flash the top of the page.
// A linked entry gets its id back with its content, so scripts that wait for that id find the entry filled in.
const early = (inside) => `(function(){try{var h=decodeURIComponent(location.hash.slice(1)),a=document.getElementById('app'),m=${JSON.stringify(inside)},t=h&&document.getElementById(m[h]&&m.hasOwnProperty(h)?m[h]:h),v=a.querySelectorAll('main');
if(t&&t.classList.contains('sec'))t=t.closest('.entry');
if(t&&!t.classList.contains('entry'))t=null;
if(v[1]&&(h==='rediscovered'||(t&&v[1].contains(t)))){v[0].hidden=true;v[1].hidden=false;var l=a.querySelectorAll('.tabs a');l[0].removeAttribute('aria-current');l[1].setAttribute('aria-current','page');a.querySelector('.rail').style.visibility='hidden'}
if(t){if(t.classList.contains('wait'))t.removeAttribute('id');a.classList.add('going');setTimeout(function(){a.classList.remove('going')},3000)}}catch(e){}})()`.replace(/\n/g, '');

// PDFs are typeset only for a build. A machine without LaTeX builds the site without them; CI must have it.
function prints() {
  if (engine()) return true;
  const why = 'pdflatex was not found, so the proofs get no PDF. Install TeX Live or MacTeX to build them.';
  if (process.env.CI) throw new Error(why);
  console.warn(`warning: ${why}`);
  return false;
}

async function site(print) {
  const page = buildPage(dir, scenes, print);
  const add = (base, data) => {
    const name = `${base}.${crypto.createHash('sha256').update(data).digest('base64url').slice(0, 10)}.woff2`;
    page.files.set(name, data);
    return `./assets/${name}`;
  };
  const tex = path.resolve('node_modules/katex/dist');
  const { css: faces, first } = await textFaces(page.text, add);
  const katex = fs.readFileSync(`${tex}/katex.min.css`, 'utf8')
    .replace(/,url\([^)]+\) format\("(?:woff|truetype)"\)/g, '')
    .replace(/url\((fonts\/[^)]+)\)/g, (_, u) => `url(${add(path.basename(u, '.woff2'), fs.readFileSync(`${tex}/${u}`))})`);
  const css = (faces + katex + fs.readFileSync(style, 'utf8')).replace(/\/\*[\s\S]*?\*\//g, '').replace(/\s*\n\s*/g, ' ').replace(/\s*([{};])\s*/g, '$1');
  const sheet = `page.${crypto.createHash('sha256').update(css).digest('base64url').slice(0, 10)}.css`;
  if (page.pages.length) page.files.set(sheet, css.replace(/url\(\.\/assets\//g, 'url(./'));
  return {
    files: page.files,
    pages: page.pages,
    shared: `<link rel="preload" href="${first}" as="font" type="font/woff2" crossorigin><link rel="stylesheet" href="./assets/${sheet}">`,
    font: `<link rel="preload" href="${first}" as="font" type="font/woff2" crossorigin>`,
    head: `<style>${css}</style>`,
    body: `${page.html}<script>${early(page.inside)}</script>`,
  };
}

// One proof's page, a folder below the front page.
const alone = (html, s, p) => html.replace(/"\.\/assets\//g, '"../assets/')
  .replace('<title>Proofs</title>', () => `<title>${esc(p.title)}</title><link rel="canonical" href="${p.url}"><meta name="description" content="${esc(p.about)}"><meta property="og:type" content="article"><meta property="og:title" content="${esc(p.title)}"><meta property="og:description" content="${esc(p.about)}"><meta property="og:url" content="${p.url}">${s.shared.replace(/\.\/assets\//g, '../assets/')}`)
  .replace('<div id="app"></div>', () => p.html);

function proofs() {
  let built, shell, print = false;
  const get = () => (built ||= site(print));
  return {
    name: 'proofs',
    configResolved(c) { print = c.command === 'build' && prints(); },
    buildStart() { built = null; },
    async generateBundle() {
      for (const [name, source] of (await get()).files) this.emitFile({ type: 'asset', fileName: `assets/${name}`, source });
    },
    // After Vite has read the page, so it leaves these links and the inline style alone.
    transformIndexHtml: { order: 'post', handler: async (html) => { const s = await get(); shell = html; return html.replace('</title>', () => `</title>${s.font}`).replace('</head>', () => `${s.head}</head>`).replace('<div id="app"></div>', () => s.body); } },
    writeBundle: { order: 'post', async handler({ dir: out }) {
      const s = await get();
      for (const p of s.pages) {
        fs.mkdirSync(path.join(out, p.id), { recursive: true });
        fs.writeFileSync(path.join(out, p.id, 'index.html'), alone(shell, s, p));
        // A published paper brings its own PDF.
        if (p.given) fs.copyFileSync(path.resolve('papers', `${p.id}.pdf`), path.join(out, p.id, `${p.id}.pdf`));
      }
      const urls = new Map(s.pages.map((p) => [p.id, p.url]));
      if (print) await printAll(s.pages.filter((p) => p.doc && !p.given).map((p) => ({ id: p.id, doc: { ...p.doc, url: p.url } })), out, (id) => urls.get(id));
    } },
    configureServer(server) {
      server.middlewares.use(async (req, res, next) => {
        const name = req.url.match(/\/assets\/([^/?]+)/)?.[1];
        const data = name && (await get().catch(() => null))?.files.get(name);
        if (!data) return next();
        res.setHeader('Content-Type', TYPES[name.split('.').pop()]);
        res.end(data);
      });
      server.watcher.add([dir, scenes, checks, style]);
      server.watcher.on('all', (_, file) => {
        if (![dir, scenes, checks].some((d) => file.startsWith(d)) && file !== style) return;
        built = null;
        server.ws.send({ type: 'full-reload' });
      });
    },
  };
}

export default defineConfig({ plugins: [proofs()], base: './' });
