# Manuscript and independent finite checks

[Return-cycle discounts in lower bounds for superpermutations on multiples of three](paper.pdf) (PDF; [LaTeX source](paper.tex), [Python finite-check script](check.py)). 27 December 2026, six pages. The manuscript covers the independently checked uniform result and the stronger, separate fifteen-symbol result. It is a research write-up, not a peer-reviewed publication or an official Almanac acceptance.

The uniform Lean source is unchanged from commit [2b297f85ce0e839e7ac7e8758e738db95df40ec1](https://github.com/osmankaancesur/superpermutation-return-cycle-bound/tree/2b297f85ce0e839e7ac7e8758e738db95df40ec1), submitted as [L-0056](https://superpermutations.com/lean/L-0056). The distinct fixed-size proof is [L-0053](https://superpermutations.com/lean/L-0053). This later paper-only commit does not change those submitted commits. Both formal results await Almanac mathematical interpretation.

The manuscript discloses the role of OpenAI ChatGPT and Codex agents in the mathematical development, formalization and writing, and cites upstream work. Run `python3 paper/check.py` without optimization to reproduce the finite arithmetic and collision checks; those checks complement rather than replace Lean.

The manuscript and companion check script are shared for public reading and evaluation. No separate reuse license is asserted for these files; this does not alter the inherited source-code licenses and notices at the repository root, or rights provided by applicable law and GitHub's terms.

## SHA-256 of the audited files

- PDF: `690d3a603dddd51a6dbf42d31f3dc305be43c45cc55bd6601e10afa8d0f01b9e`
- TeX: `9842415c598da83a975cc42ded07425cd3621b532cb5b9fa85237df11245a4f6`
