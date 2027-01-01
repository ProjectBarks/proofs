// The share action under a proof's title: the device's share sheet where there is one, else a copied link.
import { ICON } from './markup.js';

const rest = new WeakMap();
function tell(b, label, said, ok) {
  clearTimeout(rest.get(b));
  const show = (icon, l, t, on) => {
    b.firstElementChild.outerHTML = icon;
    b.lastElementChild.textContent = l;
    b.nextElementSibling.textContent = t;
    b.classList.toggle('ok', on);
  };
  show(ok ? ICON.done : ICON.share, label, said, ok);
  rest.set(b, setTimeout(() => show(ICON.share, 'Share', '', false), ok ? 2400 : 6000));
}
// When the clipboard is closed to the page, the link is offered selected for copying by hand.
function offer(b, url) {
  const box = b.parentElement;
  let field = box.querySelector('input');
  if (!field) {
    field = Object.assign(document.createElement('input'), { readOnly: true, value: url });
    field.setAttribute('aria-label', 'Link to this proof');
    field.addEventListener('blur', () => field.remove());
    box.append(field);
  }
  field.focus();
  field.select();
}
export async function share(b, title) {
  const url = new URL(b.dataset.href, location.href).href;
  if (navigator.share && (!navigator.canShare || navigator.canShare({ title, url }))) {
    try { return await navigator.share({ title, url }); } catch (e) { if (e.name === 'AbortError') return; }
  }
  try {
    await navigator.clipboard.writeText(url);
    tell(b, 'Link copied', 'Link copied', true);
  } catch {
    tell(b, 'Copy this link', 'The link could not be copied. Copy it from the field.', false);
    offer(b, url);
  }
}
