// Record the ```manim scene of each proof as vector data the page replays.
// npm run render            records every new or changed scene
// npm run render -- <id>    records one scene
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { spawn } from 'node:child_process';
import { extractScene, sceneHash } from './compile.mjs';

const ids = process.argv.slice(2).filter((a) => !a.startsWith('--'));
const out = path.resolve('animations');
const lib = path.resolve('manim');
fs.mkdirSync(out, { recursive: true });

const venv = path.join(os.homedir(), '.manimgl', 'bin', 'python');
const python = process.env.MANIM_PYTHON || venv;
const headless = process.platform === 'linux' && !process.env.DISPLAY;

function run(cmd, argv, opts) {
  return new Promise((resolve, reject) => {
    const child = spawn(cmd, argv, { ...opts, stdio: ['ignore', 'pipe', 'pipe'] });
    let log = '';
    child.stdout.on('data', (d) => (log += d));
    child.stderr.on('data', (d) => (log += d));
    child.on('error', (e) => reject(new Error(`${cmd}: ${e.message}`)));
    child.on('close', (code) => (code === 0 ? resolve(log) : reject(new Error(log.slice(-3000)))));
  });
}

async function record(id, code) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'scene-'));
  try {
    fs.writeFileSync(path.join(dir, 'scene.py'), code);
    fs.copyFileSync(path.join(lib, 'config.yml'), path.join(dir, 'custom_config.yml'));
    const argv = [path.join(lib, 'record.py'), 'scene.py', 'out.json'];
    const env = { ...process.env, PYTHONPATH: lib, PYTHONWARNINGS: 'ignore', PYTHONDONTWRITEBYTECODE: '1' };
    const log = headless ? await run('xvfb-run', ['-a', python, ...argv], { cwd: dir, env }) : await run(python, argv, { cwd: dir, env });
    for (const w of log.match(/warning: .*/g) || []) console.warn(`${id}: ${w}`);
    const data = JSON.parse(fs.readFileSync(path.join(dir, 'out.json'), 'utf8'));
    fs.writeFileSync(path.join(out, `${id}.json`), JSON.stringify({ hash: sceneHash(code), ...data }));
    console.log(`${id}: recorded ${Math.round(data.duration)}s`);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

const jobs = [];
for (const f of fs.readdirSync('proofs').filter((f) => f.endsWith('.md') && !f.startsWith('_'))) {
  const id = path.basename(f, '.md');
  if (ids.length && !ids.includes(id)) continue;
  const code = extractScene(fs.readFileSync(path.join('proofs', f), 'utf8').replace(/\r\n/g, '\n'));
  if (!code) continue;
  const file = path.join(out, `${id}.json`);
  if (!ids.length && fs.existsSync(file) && JSON.parse(fs.readFileSync(file, 'utf8')).hash === sceneHash(code)) continue;
  jobs.push([id, code]);
}
if (!jobs.length) console.log('Nothing to record.');
else if (!fs.existsSync(python)) {
  console.error('ManimGL is not installed. Run: npm run setup-manim');
  process.exit(1);
}
const results = await Promise.allSettled(jobs.map(([id, code]) => record(id, code)));
results.forEach((r, i) => {
  if (r.status === 'rejected') {
    console.error(`${jobs[i][0]} failed:\n${r.reason.message}`);
    process.exitCode = 1;
  }
});
