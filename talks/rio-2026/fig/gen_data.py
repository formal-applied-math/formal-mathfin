"""Regenerate the plot data of the RiO 2026 deck (standard library only).

    python3 talks/rio-2026/fig/gen_data.py

Writes, next to this file:
  callcurves.dat  Black-Scholes call value against spot at three times to expiry, and the payoff
  vogt.dat        raw SVI total variance and Durrleman's function g for Axel Vogt's parameters
                  (Gatheral and Jacquier, Arbitrage-free SVI volatility surfaces, 2014, Example 3.1)

The plots are illustrations. Nothing in the library depends on them.
"""
from math import erf, exp, log, sqrt
from pathlib import Path

HERE = Path(__file__).parent


def Phi(x: float) -> float:
    return 0.5 * (1.0 + erf(x / sqrt(2.0)))


def bs_call(s: float, k: float, r: float, sigma: float, tau: float) -> float:
    if tau <= 0.0:
        return max(s - k, 0.0)
    d1 = (log(s / k) + (r + 0.5 * sigma * sigma) * tau) / (sigma * sqrt(tau))
    d2 = d1 - sigma * sqrt(tau)
    return s * Phi(d1) - k * exp(-r * tau) * Phi(d2)


def call_curves() -> None:
    k, r, sigma = 100.0, 0.0, 0.2
    taus = (1.0, 0.25, 0.04)
    rows = ["s c100 c025 c004 payoff"]
    for i in range(0, 241):
        s = 70.0 + 0.25 * i
        vals = [bs_call(s, k, r, sigma, t) for t in taus]
        rows.append(" ".join(f"{v:.5f}" for v in [s, *vals, max(s - k, 0.0)]))
    (HERE / "callcurves.dat").write_text("\n".join(rows) + "\n")


def vogt() -> None:
    a, b, m, rho, sig = -0.0410, 0.1331, 0.3586, 0.3060, 0.4153
    rows = ["k w g"]
    gmin = (1e9, 0.0)
    for i in range(0, 601):
        k = -1.5 + 0.005 * i
        root = sqrt((k - m) ** 2 + sig * sig)
        w = a + b * (rho * (k - m) + root)
        w1 = b * (rho + (k - m) / root)
        w2 = b * sig * sig / root ** 3
        g = (1.0 - k * w1 / (2.0 * w)) ** 2 - (w1 * w1 / 4.0) * (1.0 / w + 0.25) + w2 / 2.0
        assert w > 0.0
        gmin = min(gmin, (g, k))
        rows.append(f"{k:.4f} {w:.6f} {g:.6f}")
    (HERE / "vogt.dat").write_text("\n".join(rows) + "\n")
    print(f"Vogt: min g = {gmin[0]:.4f} at k = {gmin[1]:.3f}")


if __name__ == "__main__":
    call_curves()
    vogt()
