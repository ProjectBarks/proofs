import crypto from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';
import { defineConfig } from 'vite';
import { textFaces } from './scripts/fonts.mjs';
import { buildPage } from './scripts/page.mjs';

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
if(h==='rediscovered'||(t&&v[1].contains(t))){v[0].hidden=true;v[1].hidden=false;var l=a.querySelectorAll('.tabs a');l[0].removeAttribute('aria-current');l[1].setAttribute('aria-current','page');a.querySelector('.rail').style.visibility='hidden'}
if(t){if(t.classList.contains('wait'))t.removeAttribute('id');a.classList.add('going');setTimeout(function(){a.classList.remove('going')},3000)}}catch(e){}})()`.replace(/\n/g, '');

async function site() {
  const page = buildPage(dir, scenes);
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
  return {
    files: page.files,
    font: `<link rel="preload" href="${first}" as="font" type="font/woff2" crossorigin>`,
    head: `<style>${css}</style>`,
    body: `${page.html}<script>${early(page.inside)}</script>`,
  };
}

function proofs() {
  let built;
  const get = () => (built ||= site());
  return {
    name: 'proofs',
    buildStart() { built = null; },
    async generateBundle() {
      for (const [name, source] of (await get()).files) this.emitFile({ type: 'asset', fileName: `assets/${name}`, source });
    },
    // After Vite has read the page, so it leaves these links and the inline style alone.
    transformIndexHtml: { order: 'post', handler: async (html) => { const s = await get(); return html.replace('</title>', () => `</title>${s.font}`).replace('</head>', () => `${s.head}</head>`).replace('<div id="app"></div>', () => s.body); } },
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
