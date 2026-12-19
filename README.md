# Distinct permanental minors: a quadratic lower bound with constant above 1/4

Lean 4 proof by Matthew Fong (Tonbridge School, Tonbridge, UK), December 2026.

**Source.** Problem 2 of [arXiv:2612.09549](https://arxiv.org/abs/2612.09549), on h(m), the largest number of distinct permanental minors of an m×m binary matrix.

For every m ≥ 22, h(m) ≥ 0.9999·m² − 107m, so the constant can be taken above 1/4 (`P011.main_theorem`). For every m ≥ 5, h(m) ≥ 1 + max{2m−3, ⌊(m−1)²/4⌋+2}, a strict improvement at every order from five (`P020.main_theorem`).

## What is checked

Every push runs [`.github/workflows/lean.yml`](.github/workflows/lean.yml), which builds `Problems/P011.lean` `Problems/P020.lean` against a pinned Mathlib, confirms that the files contain no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe` or `opaque`, checks that `P011.main_theorem` `P020.main_theorem` use only `propext`, `Classical.choice` and `Quot.sound`, and re-checks the compiled proofs with `leanchecker`.

## Build it yourself

```bash
git clone https://github.com/matthewfongappdev-lgtm/permanental-minors-quadratic-bound
cd permanental-minors-quadratic-bound
lake exe cache get
lake build
bash scripts/check.sh
```

Lean `v4.37.0-rc2`, Mathlib commit `bdc725ffaa1df8a7d6e06c6ea92c75b5b98ffe96`.

## How the result was found

The result was found with an automated pipeline in which large language models (OpenAI GPT and Anthropic Claude models) proposed problems, wrote proofs, reviewed each other's work and produced this Lean formalisation. The author designed the pipeline, selected the problems and made all judgement calls. No result relies on trusting a model: the theorems are machine-checked.
