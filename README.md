# Digit Sums of Powers: Separated Squares, Ternary Weight Thresholds, and Shifted Dudeney Equations

**Author:** Chang'ao Liu *(completed in collaboration with **Gemini 4 Carbon** and **GPT 6.2 Astra**)*  
**Repository:** <https://github.com/LiuChang-ao/digit-sum-powers-formal>

**[Paper (PDF)](paper.pdf)** · **[Paper Source](paper/main.tex)** · **[Challenge Spec](lean/Challenge.lean)** · **[Lean Solution](lean/Solution.lean)** · **[Audit Report](outputs/audit_report.json)** · **[Formalization Metadata](formalization.yaml)**

This repository contains a concise mathematical paper together with a self-contained, `sorry`-free **Lean 4** formalization investigating two closely related problems on base $b$ digit sums $s_b(n)$ of integer powers:

1. **Equal digit weights of $n$ and $n^2$ (`Theorems A1–A3`)**: For base $q \ge 3$, Hare, Laishram, and Stoll (*Int. J. Number Theory* 2011, [arXiv:1001.4170](https://arxiv.org/abs/1001.4170), Theorem 1.5) proved that $\mathcal{F}_q(k) = \lbrace n \in \mathbb{N} : q \nmid n,\enspace s_q(n) = s_q(n^2) = k \rbrace$ is infinite if and only if $(q - 1) \mid k(k - 1)$ whenever **$k \ge 94(q - 1)$**.
   - **Ternary threshold reduction ($q = 3$)**: Using 167 explicit two-block seeds certified inside the Lean 4 kernel, we prove that $\mathcal{F}_3(k)$ is infinite for $k \in \lbrace 17, 21, 22 \rbrace$ and **every $24 \le k \le 187$**. Combined with HLS Theorem 1.5 for $k \ge 188$, this lowers the sufficient uniform ternary threshold from **$188$ to $24$**.
   - **Small-weight ternary boundary**: We prove $\mathcal{F}_3(1) = \lbrace 1 \rbrace$, $\mathcal{F}_3(2) = \lbrace 2 \rbrace$, and establish an unconditional obstruction at weight $k = 3$: **no positive integer $n \ge 1$ (even divisible by $3$) satisfies $s_3(n) = s_3(n^2) = 3$**, despite $3(3-1) \equiv 0 \pmod 2$.
   - **Uniform family for all bases $q \ge 5$**: The explicit seed $u_q = q^{13} - (q - 1) q^7 - 1$ yields $u_q(q^s + 1) \in \mathcal{F}_q(24(q - 1))$ for all $s \ge 27$, realizing weight $24(q - 1)$ infinitely often in every base $q \ge 5$.
2. **Shifted and classical Dudeney equations (`Theorems B1–B2`)**: For $s_b(n^k) = n + c$ ($N_b(k) = |\lbrace n \ge 1 : s_b(n^k) = n + k \rbrace|$), extending Koppelaar and Nasehpour ([arXiv:2008.08187](https://arxiv.org/abs/2008.08187)) and OEIS [A046471](https://oeis.org/A046471) / [A399791](https://oeis.org/A399791):
   - **Infinite carry-free radix families**: For all $s, k \ge 2$ with $\max(s, k) \ge 3$, $b = s^k - s - k + 1$ and $n = s^k - k$ satisfy $s_b(n^k) = n + k$, while $b' = s^k - s + 1$ and $n' = s^k$ satisfy the classical Dudeney equation $s_{b'}((n')^k) = n'$.
   - **Universal separated-binomial classification ($r \ge 2$)**: Across all $b, r, k \ge 2$ and $a, c_0 \ge 1$ whose binomial expansion $(aX + c_0)^k$ has coefficients strictly below $b^r$, the parameter space collapses to exactly **69** candidate triples $(b, r, k)$ ($2 \le b \le 22,\enspace 2 \le r \le 5$), and $s_b((a b^r + c_0)^k) \ge a b^r + c_0$ holds **if and only if** $(b, r, k, a, c_0) \in \lbrace (2, 2, 3, 1, 1),\thinspace (6, 2, 7, 1, 1) \rbrace$ ($s_2(5^3) = 6 = 5 + 1$ and $s_6(37^7) = 38 = 37 + 1$). Higher-degree separated polynomials ($\deg(P) \ge 2$) satisfy $s_b(P(b^r)^k) < P(b^r)$ universally (Proposition 4.2, verified in paper + `scripts/verify_blocks.py`).
   - **Modular sieve & unbounded one-digit multiplicity**: Whenever $3 \mid (b - 1)$ and $c \equiv 1 \pmod 3$, $s_b(n^k) = n + c$ has no solutions $n, k \ge 1$. Conversely, for $b \ge 5$ and $1 \le n < b$, $s_b(n^2) = n + 2 \iff 2 \le n \le b - 2 \text{ and } (b - 1) \mid (n - 2)(n + 1)$, implying $\limsup_{b \to \infty} N_b(2) = \infty$.

---

## Theorem-to-Lean Cross-Reference (`lean/Challenge.lean`)

All 15 exported Lean theorems are stated purely in terms of upstream Mathlib primitives (`(Nat.digits b n).sum`, `Set.Infinite`, `Set.ncard`, `Finset.Ico`, `Nat.choose`) in [`lean/Challenge.lean`](lean/Challenge.lean) with `"definition_names": []` in [`lean/comparator.json`](lean/comparator.json) to prevent statement smuggling.

| Paper Result | `Challenge.lean` Declaration(s) | Proof Module | Summary |
|---|---|---|---|
| **Theorem A1** | `hls_splice`, `hls_uniform_family`, `hls_uniform_infinite` | `Uniform.lean` | Two-block splicing criterion & infinite family at weight $24(q-1)$ for all $q \ge 5$ |
| **Theorem A2** | `ternary_infinite` | `TernarySeeds.lean` | Infinitude of $\mathcal{F}_3(k)$ for $k \in \lbrace 17, 21, 22 \rbrace \cup [24, 187]$ (167 kernel certificates) |
| **Theorem A3** | `ternary_weight_one`, `ternary_weight_two`, `ternary_weight_three` | `Small.lean` | $\mathcal{F}_3(1)=\lbrace 1 \rbrace$, $\mathcal{F}_3(2)=\lbrace 2 \rbrace$, and impossibility of $s_3(n)=s_3(n^2)=3$ for all $n \ge 1$ |
| **Theorem B1(i)** | `dudeney_families` | `Families.lean` | Carry-free infinite radix families for $s_b(n^k) = n + k$ and $s_{b'}(n'^k) = n'$ |
| **Theorem B1(ii)** | `block_candidate_bounds`, `block_candidate_count`, `block_classification`, `block_values` | `Blocks.lean` | Reduction to 69 triples ($b \le 22, r \le 5$) and unique $c=1$ exceptions $(2,2,3)$ & $(6,2,7)$ |
| **Theorem B2(i)** | `mod_three_sieve` | `Shift.lean` | Universal emptiness when $3 \mid (b - 1)$ and $c \equiv 1 \pmod 3$ |
| **Theorem B2(ii)** | `one_digit_square`, `one_digit_unbounded` | `Shift.lean` | Exact single-digit carry criterion and unbounded multiplicity $\limsup_{b\to\infty} N_b(2) = \infty$ |

> **Supplementary paper results outside `Challenge.lean`:** Corollary 3.1 combines `ternary_infinite` with HLS [Theorem 1.5] for $k \ge 188$; Proposition 4.2 proves $s_b(P(b^r)^k) < P(b^r)$ for $\deg(P) \ge 2$ with integer verification in `scripts/verify_blocks.py`; Section 6 gives the certified base-10 census for $1 \le k \le 500$ in `outputs/counts_1_500.json`.

---

## Verification & Anti-Smuggling Audit

| Check | Result |
|---|---|
| **Toolchain & Mathlib** | `leanprover/lean4:v4.33.1` · Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` |
| **Clean Project Build** | **~22 s** on WSL2 against precompiled Mathlib `.olean` cache (budget: `< 60 s`) |
| **Signature Fidelity** | 15 independent `Consumer.lean` examples typecheck `@Solution.<thm>` against the exact types parsed from `Challenge.lean` |
| **Kernel Replay** | `leanchecker --verbose` replays all 9 proof modules (`DigitSumPowers.*` + `Solution`) from `.olean` imports |
| **Permitted Axioms** | Every exported theorem uses **only** `{propext, Classical.choice, Quot.sound}` (`#print axioms`) |
| **Forbidden Tokens** | **0** occurrences of `sorry`, `sorryAx`, `admit`, `axiom`, `native_decide`, `unsafe`, `skipKernelTC` (and `decide +native`) across `Solution.lean` and all `DigitSumPowers/*.lean` files |
| **Upstream Drafts** | Both `ecosystem/formal_conjectures_drafts/*.lean` files typecheck cleanly against `google-deepmind/formal-conjectures` (`5bd8bfb9def462c19a87d2d275af3db3341dc727`) |

> **Note on Comparator / Palomar toolchains:** This repository pins `leanprover/lean4:v4.33.1` (matching `anthropics/formal-math` packages such as `eth/` and `3sum-apsp/`), verified via `leanchecker` and `lean/comparator.json` (`"enable_nanoda": true`). Direct web upload to `submit.palomar-registry.org` currently targets `v4.35.0-rc2+` with built-in `lake comparator`; standalone [`leanprover/comparator`](https://github.com/leanprover/comparator) can be run directly against `lean/comparator.json` on `v4.33.1`.

---

## Reproducing Everything

### Linux / WSL2 / GitHub Actions
With [`elan`](https://github.com/lean-lang/elan), `git`, and Python 3.10+ installed:

```bash
# 1. Fetch precompiled Mathlib cache and build the Lean 4 project
(cd lean && lake exe cache get && lake build)

# 2. Run the independent clean-room Lean replay, axiom audit, and static token scan
python3 scripts/audit_formalization.py

# 3. Verify finite polynomial-block reductions, ternary certificates, and k <= 500 decimal census
python3 scripts/verify_blocks.py
python3 scripts/search_hls_seeds.py --verify-only
python3 scripts/count_solutions.py --max-k 500 --output outputs/counts_1_500.json
```

### Windows + WSL2 Full Replay (including PDF compilation)
From the parent `uv` workspace on Windows (with PowerShell 7, WSL2 `Ubuntu-22.04`, and TeX Live 2025):

```powershell
& 'C:\Users\lcada\AppData\Local\Microsoft\WindowsApps\pwsh.exe' -NoProfile -File .\digit_sum_powers_formal_20261126\scripts\reproduce.ps1
```

---

## Ecosystem Contributions (`ecosystem/`)

- **OEIS ([`ecosystem/oeis_N10_submission.txt`](ecosystem/oeis_N10_submission.txt), [`ecosystem/b399791.txt`](ecosystem/b399791.txt))**: Cross-checks our certified $1 \le k \le 500$ decimal enumeration against existing entries [A399791](https://oeis.org/A399791) ( $N_{10}(k)$ ) and [A353159](https://oeis.org/A353159) (exponents $k$ with $N_{10}(k) > 0$), provides the 500-term `b-file` [`b399791.txt`](ecosystem/b399791.txt) extending `A399791` from $k = 100$ to $k = 500$, and prepares two ready-to-submit new sequences: (1) the sum of all roots $n$ of $s_{10}(n^k) = n + k$, and (2) mod-9 admissible exponents $k$ with $N_{10}(k) = 0$ (`60, 128, 138, 164, 198, 216, ...`, the diagonal analogue of [A133509](https://oeis.org/A133509)).
- **Google DeepMind Formal Conjectures ([`ecosystem/formal_conjectures_drafts/`](ecosystem/formal_conjectures_drafts/))**: Typechecked PR-ready files targeting `FormalConjectures/Arxiv/2203.05451/BinaryDigitsSquare.lean` (Aloui et al.'s open Conjecture 1 on binary weights $k \in \lbrace 14, 15 \rbrace$) and `FormalConjectures/OEIS/133509.lean` (API equivalence theorems, open infinitude question, and M. F. Hasler's proposed upper bound for $m \mapsto s_{10}(m^k)$ fixed points).

---

## 中文简介

**作者：** Chang'ao Liu（与 **Gemini 4 Carbon** 及 **GPT 6.2 Astra** 协作完成）

本仓库采用 **精炼数学短文 ([`paper.pdf`](paper.pdf)) + 零 `sorry` Lean 4 形式化证明 ([`lean/`](lean/))** 的发布范式，围绕幂的 $b$ 进制数位和 $s_b(n^k)$ 完成两项核心结果，且全部 **15** 条公开定理均仅依赖 Lean 标准三公理 `{propext, Classical.choice, Quot.sound}`（零 `native_decide`，WSL2 净室重编仅需约 22 秒）：

1. **推进 Hare–Laishram–Stoll (2011) 悬置 15 年的三进制平方等数位和阈值**：利用 167 组经 Lean 内核精确检验的二块拼接种子，证明对 $k \in \lbrace 17, 21, 22 \rbrace$ 及全部 $24 \le k \le 187$ ，存在无穷多个不被 $3$ 整除的正整数 $n$ 满足 $s_3(n) = s_3(n^2) = k$ ；结合 HLS 定理（ $k \ge 188$ ），将三进制统一充分阈值从 **$188$ 降至 $24$** 。同时证明 $k = 3$ 时对一切 $n \ge 1$ 均无解，并对任意进制 $q \ge 5$ 给出实现权重 $24(q-1)$ 的显式无穷族。
2. **广义与平移 Dudeney 方程 $s_b(n^k) = n + c$ 的分块分类与解重数无界性**：给出全部 $k, s \ge 2$ （ $\max(s,k) \ge 3$ ）下的无进位无穷进制族；证明块宽 $r \ge 2$ 的分离二项式展开经严格不等式收缩至恰好 **69** 组候选参数，满足 $s_b(n^k) \ge n$ 的例外在全空间中仅有 $(b,r,k,a,c_0) = (2,2,3,1,1)$ （ $s_2(5^3)=6$ ）与 $(6,2,7,1,1)$ （ $s_6(37^7)=38$ ）两例；最后证明单数位进位平方解满足精确同余判据并导出 $\limsup_{b \to \infty} N_b(2) = \infty$ ，同时附带十进制 $1 \le k \le 500$ 的完整认证数据与 OEIS / `formal-conjectures` 贡献草案。

Licensed under [Apache-2.0](LICENSE).
