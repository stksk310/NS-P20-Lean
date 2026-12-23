"""Use the faster checkers of P20/Fast in a generated module.

Certificate data and theorem statements stay as generated; only the proof `by decide +kernel` of a
certificate check and the import lines change.
"""
import re

# folder: modules to import, and (pattern before the proof, proof, lemma)
RULES = {
    "Tables": (["Groups"], [(r"(: groupOK false \S+ = true ):= by decide \+kernel$", "groupK_sound")]),
    "MidTables": (["Groups"], [(r"(: midGroupOK \S+ = true ):= by decide \+kernel$", "midGroupK_sound")]),
    "Pairs": (["Groups", "Cover"], [(r"(: checkPairCase [^:]* = true ):= by decide \+kernel$", "pairF_sound"),
                                    (r"(: covB [^:]* = true ):= by\s+decide \+kernel$", "covB_fast")]),
    "MidPairs": (["Groups", "Cover"], [(r"(: checkPairCase [^:]* = true ):= by decide \+kernel$", "pairF_sound"),
                                       (r"(  refine ⟨)by decide \+kernel(?=, fun c hc => \?_⟩$)", "covM_fast")]),
    "TwoColour": (["ChainSound"], [(r"(: partOK sel89 \d+ \d+ \S+ = true ):= by\s+decide \+kernel$", "partK_sound")]),
    "TwoColourMid": (["ChainSound"], [(r"(: groupOK \d+ \([^)]*\) \S+ \S+ = true ):= by\s+decide \+kernel$", "midsK_sound")]),
}


def fast(folder, text):
    if folder not in RULES:
        return text
    modules, rules = RULES[folder]
    for pattern, lemma in rules:
        eq = "" if pattern.startswith("(  refine") else ":= "
        text, n = re.subn(pattern, rf"\1{eq}P20.Fast202.{lemma} (by decide +kernel)", text, flags=re.M)
        assert n, f"no certificate check found for {lemma}"
    lines = text.split("\n")
    last = max(i for i, l in enumerate(lines) if l.startswith("public import "))
    return "\n".join(lines[:last + 1] + ["public import P20.Fast." + m for m in modules] + lines[last + 1:])
