#!/usr/bin/env python3
"""TRUSTED. Static scan of the solver's Lean files. Deterministic; fails closed.

The solver writes ordinary definitions, lemmas and tactic proofs. Anything that can fake a proof,
skip the kernel, run code while Lean elaborates, or touch the environment is rejected here, before
any solver file is compiled.
"""
import pathlib, re, sys

root = pathlib.Path(__file__).resolve().parent.parent
ALLOWED_IMPORT = re.compile(r"^(Mathlib|stoch_to_det|Solution|Challenge\.A3|Batteries|Aesop)(\.|$)")
FORBIDDEN = [
    # no proof at all
    r"\bsorry\b", r"\badmit\b", r"\baxiom\b", r"\bopaque\b",
    # compiled code trusted in place of the kernel
    r"native", r"ofReduceBool", r"ofReduceNat", r"implemented_by", r"\bextern\b", r"\bcsimp\b",
    r"\bunsafe\b", r"\bpartial\b",
    # code that runs while Lean elaborates
    r"\belab\b", r"\belab_rules\b", r"\bmacro\b", r"\bmacro_rules\b", r"\bsyntax\b",
    r"declare_syntax_cat", r"\binitialize\b", r"builtin_initialize", r"\brun_cmd\b",
    r"\brun_elab\b", r"\brun_meta\b", r"\brun_tac\b", r"\bby_elab\b", r"eval%", r"#eval",
    r"#exit", r"#guard", r"#test", r"\bIO\b", r"MetaM", r"TacticM", r"TermElabM",
    r"CommandElabM", r"CoreM", r"MacroM", r"\bLean\b",
    # the environment and the kernel
    r"skipKernelTC", r"\bdebug\.", r"\baddDecl\b", r"\baddAndCompile\b", r"\bsetEnv\b",
    r"\bmodifyEnv\b", r"Environment", r"Kernel\.",
    # the meaning of names and symbols
    r"\bnotation\b", r"\binfix[lr]?\b", r"\bprefix\b", r"\bpostfix\b", r"\bexport\b",
    r"namespace\s+A3Challenge", r"namespace\s+stoch_to_det", r"namespace\s+CheckA3",
    r"_root_\s*\.\s*(?:A3Challenge|stoch_to_det|CheckA3)",
]
# `set_option` is allowed only for options that tune search effort or printing.
OPTION_OK = re.compile(
    r"^(maxHeartbeats|maxRecDepth|synthInstance\.\w+|maxSynthPendingDepth|linter\.[\w.]+|pp\.[\w.]+"
    r"|autoImplicit|relaxedAutoImplicit|profiler|profiler\.[\w.]+|trace\.[\w.]+|diagnostics"
    r"|diagnostics\.[\w.]+|exponentiation\.threshold|backward\.[\w.]+|simprocs|aesop\.[\w.]+)$")
INVISIBLE = {0x00AD, 0x200B, 0x200C, 0x200D, 0x200E, 0x200F, 0x2028, 0x2029, 0x202A, 0x202B,
             0x202C, 0x202D, 0x202E, 0x2060, 0x2066, 0x2067, 0x2068, 0x2069, 0xFEFF}


def strip_comments(text):
    """Remove Lean comments exactly as the Lean lexer delimits them when no string literal or
    quoted name is present: `--` runs to the end of the line, `/-` ... `-/` nests, and inside a
    block comment `--` means nothing. Newlines are kept so line numbers stay right."""
    out, i, n, depth = [], 0, len(text), 0
    while i < n:
        two = text[i:i + 2]
        if depth:
            if two == "/-":
                depth += 1; i += 2
            elif two == "-/":
                depth -= 1; i += 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
        elif two == "/-":
            depth = 1; out.append(" "); i += 2
        elif two == "--":
            while i < n and text[i] != "\n":
                i += 1
            out.append(" ")
        else:
            out.append(text[i]); i += 1
    return None if depth else "".join(out)

bad = []

if not (root / "Solution.lean").is_file():
    bad.append("Solution.lean is missing")
lean_files = sorted(root.glob("Solution/**/*.lean")) + [root / "Solution.lean"]
for f in sorted(root.glob("Solution/**/*")) + [root / "Solution.lean", root / "Solution"]:
    if f.is_symlink():
        bad.append(f"{f.relative_to(root)}: symbolic links are not allowed")

for f in lean_files:
    if not f.is_file() or f.is_symlink():
        continue
    rel = f.relative_to(root)
    try:
        text = f.read_text(encoding="utf-8")
    except UnicodeDecodeError:
        bad.append(f"{rel}: not valid UTF-8")
        continue
    if any(ord(c) in INVISIBLE or (ord(c) < 32 and c not in "\n\t\r") for c in text):
        bad.append(f"{rel}: invisible, bidirectional or control character")
    # String literals and «quoted names» could hide a comment opener from this scanner but not
    # from Lean, so the characters that start them are not allowed at all.
    for ch, name in (('"', 'double quote'), ('«', 'opening guillemet'), ('»', 'closing guillemet')):
        if ch in text:
            line = text[: text.index(ch)].count("\n") + 1
            bad.append(f"{rel}:{line}: {name} is not allowed in solution files")
    body = strip_comments(text)
    if body is None:
        bad.append(f"{rel}: unterminated block comment")
        continue
    for pat in FORBIDDEN:
        for m in re.finditer(pat, body):
            line = body[: m.start()].count("\n") + 1
            bad.append(f"{rel}:{line}: forbidden `{m.group(0)}`")
    for m in re.finditer(r"\bset_option\s+([^\s]+)", body):
        if not OPTION_OK.match(m.group(1)):
            line = body[: m.start()].count("\n") + 1
            bad.append(f"{rel}:{line}: set_option {m.group(1)} is not on the allowlist")
    for m in re.finditer(r"^\s*(?:public\s+|private\s+|meta\s+)*import\s+(.+)$", body, flags=re.M):
        for mod in m.group(1).split():
            if mod in ("all", "public", "private", "meta"):
                continue
            if mod == "Mathlib":
                bad.append(f"{rel}: `import Mathlib` is not allowed: import the Mathlib modules you use "
                           "(the umbrella import makes every build slow and the kernel replay too heavy for CI)")
            elif not ALLOWED_IMPORT.match(mod):
                bad.append(f"{rel}: import not allowed: {mod}")

if bad:
    print("SCAN FAILED")
    print("\n".join(bad))
    sys.exit(1)
print(f"scan ok ({len(lean_files)} file(s))")
