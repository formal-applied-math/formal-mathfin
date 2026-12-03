"""The program-tree figures of the deck, captured from the live docs site.

    python3 talks/rio-2026/fig/tree_figs.py [outdir]      (default: this directory)

It downloads tree.html, switches the layers of each view on, screenshots the drawing with
headless Chrome and cuts the four figures:

    tree-base.jpg         the proved tree
    tree-open.jpg         the same with the open-problem layer
    tree-literature.jpg   the same with the literature layer
    tree-trunk.jpg        the trunk of the proved tree, close up

Needs `google-chrome` on the PATH and Pillow. The page is the docs site built from main, so the
figures follow the tree as it is on the day they are captured (the deck's are of 3 December 2026).
"""
import pathlib
import subprocess
import sys
import tempfile
import urllib.request

from PIL import Image

SITE = "https://formal-applied-math.github.io/formal-mathfin/"
VIEWS = {"base": [], "open": ["open"], "literature": ["literature"]}
WINDOW = (1200, 1484)          # CSS pixels; the drawing is taller than it is wide
SCALE = 3                      # device pixels per CSS pixel
SKY = 250                      # device pixels of empty sky above the tallest branch
TRUNK = (880, 1900, 3320, 3080)  # the trunk, in device pixels of the 3600 x 4452 capture

SETTLE = """
<script>
window.addEventListener('load', () => {
  const layers = %s;
  setTimeout(() => {
    layers.forEach(l => { const b = document.querySelector('[data-layer="' + l + '"]'); if (b) b.click(); });
  }, 5000);
  setTimeout(() => {
    const box = document.getElementById('tree-box');
    const svg = document.getElementById('tree');
    document.querySelectorAll('#tree-panel, #tree-tip, .t-tools').forEach(e => e.style.display = 'none');
    document.querySelectorAll('.t-stage').forEach(e => {
      e.style.cssText = 'position:fixed;left:0;top:0;width:100vw;height:100vh;margin:0;border:0'; });
    box.style.cssText = 'position:fixed;left:0;top:0;width:100vw;height:100vh;z-index:99999;' +
      'margin:0;border:0;display:block;background:#fbfaf7';
    svg.style.width = '100vw';
    svg.style.height = '100vh';
  }, 9000);
});
</script>
"""


def capture(html: str, layers: list[str], work: pathlib.Path, name: str) -> Image.Image:
    page = html.replace("<head>", f'<head><base href="{SITE}">', 1)
    page = page.replace("</body>", SETTLE % layers + "</body>", 1)
    local = work / f"{name}.html"
    local.write_text(page)
    png = work / f"{name}.png"
    subprocess.run(
        ["google-chrome", "--headless=new", "--disable-gpu", "--no-sandbox", "--hide-scrollbars",
         f"--window-size={WINDOW[0]},{WINDOW[1]}", f"--force-device-scale-factor={SCALE}",
         "--virtual-time-budget=14000", f"--screenshot={png}", local.as_uri()],
        check=True, capture_output=True, timeout=180)
    return Image.open(png)


def save(im: Image.Image, out: pathlib.Path, width: int) -> None:
    height = round(im.height * width / im.width)
    im.resize((width, height), Image.LANCZOS).convert("RGB").save(out, quality=90, optimize=True)
    print(out.name, (width, height), out.stat().st_size)


def main() -> None:
    out = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else pathlib.Path(__file__).resolve().parent
    out.mkdir(parents=True, exist_ok=True)
    with urllib.request.urlopen(SITE + "tree.html", timeout=60) as r:
        html = r.read().decode()
    with tempfile.TemporaryDirectory() as tmp:
        work = pathlib.Path(tmp)
        for name, layers in VIEWS.items():
            im = capture(html, layers, work, name)
            save(im.crop((0, SKY, im.width, im.height)), out / f"tree-{name}.jpg", 1700)
            if name == "base":
                save(im.crop(TRUNK), out / "tree-trunk.jpg", 2200)


if __name__ == "__main__":
    main()
