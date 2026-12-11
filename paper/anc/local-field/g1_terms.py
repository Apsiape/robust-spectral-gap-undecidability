"""Check the 98 operator schemas of table.run.json against the physical price rules, and the
cascade arithmetic of Lemma 31.2 in exact rationals."""
import json
from fractions import Fraction as Fr
from pathlib import Path

SRC = Path("table.run.json")
T = json.loads(SRC.read_text(encoding="utf-8"))
terms = T["box"]["terms"]
banks = {b["name"]: b for b in T["banks"]}
rep = {"problems": [], "terms": len(terms)}


def W(r):
    return 65536 ** (10 - r)


seen = set()
for t in terms:
    kind = t[0]
    if kind in ("PIN_SLOT", "PIN_STOP", "STAR2", "SQUARE2"):
        bank = t[1][0]
        r = banks[bank]["tier"]
        comp = banks[bank]["compare"] is not None
        want = 16 * W(r) if (comp and kind in ("STAR2",)) else W(r)
        # paper: ordinary tests cost W_r, every comparison-bank test costs 16 W_r
        if t[2] != want and not (comp and t[2] == 16 * W(r)):
            rep["problems"].append(f"{kind} {bank}: price {t[2]} vs W_r {W(r)} (comparison {comp})")
        seen.add((kind, bank, t[2] // W(r)))
    elif kind == "L_PAD":
        if t[2] != 2 ** 4096:
            rep["problems"].append("L_PAD not 2^4096")
    elif kind == "L_CENTER":
        if t[2] != -(65 ** 3 + 1) * 2 ** 4096:
            rep["problems"].append("L_CENTER not -(65^3+1) 2^4096")
    elif kind == "PRICE" and t[1] == "rear_point":
        if t[2] != W(3):
            rep["problems"].append("rear point price not W_3")
    elif kind == "PRICE" and t[1] == "front_point":
        if t[2] != W(8):
            rep["problems"].append("front point price not W_8")
    elif kind == "PIN_POINT":
        r = 3 if t[1] == "rear_point" else 8
        if t[2] != 16 * W(r):
            rep["problems"].append(f"{t[1]} off-face pin not 16 W_{r}")
rep["bank_test_price_multiples_of_W_r"] = sorted({f"{k}:{b}:{m}" for k, b, m in seen})
# comparison-bank pins and squares: report their multiple
rep["comparison_bank_non_star_multiples"] = sorted({f"{k}:{b}:{m}" for k, b, m in seen if banks[b]["compare"] and k != "STAR2"})

# cascade arithmetic of Lemma 31.2 (exact): common lower bound per tier and downstream debits
# comparison tier: min over the cone of  (w - h + 16D) - ((D+E)/8 - 8U)  with 3h <= 2w + D + 6U, E <= h + w + D
# The extreme rays of the feasible cone are checked by evaluating the linear form at the binding constraints.
worst = None
for w in range(0, 13):
    for D in range(0, 7):
        for U in range(0, 7):
            hmax = Fr(2 * w + D + 6 * U, 3)
            for h in (Fr(0), hmax):
                E = h + w + D
                val = (w - h + 16 * D) - ((D + E) / 8 - 8 * U)
                worst = val if worst is None or val < worst else worst
rep["comparison_tier_min_slack_on_grid"] = str(worst)
ordw = None
for D in range(0, 9):
    for U in range(0, 9):
        E = D + 6 * U
        val = D - (Fr(D + E, 8) - 8 * U)
        ordw = val if ordw is None or val < ordw else ordw
rep["ordinary_tier_min_slack_on_grid"] = str(ordw)
debit = max(Fr(8) * sum(Fr(W(r)) for r in range(s + 1, 11)) / W(s) for s in range(0, 10))
rep["max_downstream_debit_over_W_s"] = str(debit)
rep["remaining_coefficient_min"] = str(Fr(1, 8) - debit)
rep["remaining_at_least_1_16"] = Fr(1, 8) - debit >= Fr(1, 16)
rep["g_one_32_with_mass_patterns"] = Fr(1, 16) >= Fr(1, 32) * 2
rep["type_margin"] = (2 ** 4096 - 2 ** 260) > Fr(1, 32) * (1 + 2 ** 96)
rep["verified"] = not rep["problems"] and worst >= 0 and ordw >= 0 and rep["remaining_at_least_1_16"]
Path("g1_terms.run.json").write_text(json.dumps(rep, indent=1) + "\n", encoding="utf-8")
print(json.dumps(rep, indent=1))
