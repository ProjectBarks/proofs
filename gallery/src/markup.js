// Markup shared by the build, which writes the page, and the browser.

export const esc = (s) => String(s).replace(/[&<>"]/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' })[c]);

const icon = (d) => `<svg viewBox="0 0 20 20" width="20" height="20" aria-hidden="true">${d}</svg>`;
export const ICON = {
  play: icon('<path d="M6 3.5v13l11-6.5z" fill="currentColor"/>'),
  pause: icon('<path d="M5 4h3.5v12H5zM11.5 4H15v12h-3.5z" fill="currentColor"/>'),
  replay: icon('<path d="M4 10a6 6 0 1 0 2-4.5M4 3v3.5h3.5" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round"/>'),
  off: icon('<path d="M3 7.5h3l4.5-4v13L6 12.5H3z" fill="currentColor"/><path d="M13.5 7.5l5 5m0-5l-5 5" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round"/>'),
  on: icon('<path d="M3 7.5h3l4.5-4v13L6 12.5H3z" fill="currentColor"/><path d="M13.5 7.2a4 4 0 0 1 0 5.6M16 4.8a7.4 7.4 0 0 1 0 10.4" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round"/>'),
  chevron: icon('<path d="M5 8l5 5 5-5" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round"/>'),
};

export const toggle = (logged, on) => (logged ? (on ? 'Hide our version' : 'Show our version') : on ? 'Hide the proof' : 'Read the proof') + ICON.chevron;

// Topic groups in the given order, most important entry first. Unknown topics come last.
export function byTopic(items, topics) {
  const names = [...new Set([...topics, ...items.map((p) => p.topic)])];
  return names.map((t) => [t, items.filter((p) => p.topic === t).sort((a, b) => b.importance - a.importance)]).filter(([, g]) => g.length);
}

const GLASS = '<svg width="16" height="16" viewBox="0 0 20 20" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" aria-hidden="true"><circle cx="8.5" cy="8.5" r="5.5"/><path d="M12.5 12.5L17 17"/></svg>';
export const railMarkup = (n) => `<nav class="rail" aria-label="Jump to a proof"${n < 2 ? ' hidden' : ''}><button type="button" class="ticks" aria-label="Jump to a proof" aria-controls="rail-panel" aria-expanded="false">${'<i aria-current="location"></i>'.repeat(Math.min(n, 1))}${'<i></i>'.repeat(Math.max(n - 1, 0))}</button>
    <div class="rail-panel" id="rail-panel">
      <label class="find">${GLASS}<input type="text" role="combobox" aria-label="Search proofs" aria-controls="rail-list" aria-expanded="false" aria-autocomplete="list" autocomplete="off" spellcheck="false" enterkeyhint="go"><span class="count" aria-live="polite"></span></label>
      <div class="rail-list" id="rail-list"></div>
    </div></nav>`;
