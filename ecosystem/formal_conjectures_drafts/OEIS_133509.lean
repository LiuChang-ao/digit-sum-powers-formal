/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# Exponents with a unique positive decimal digit-sum fixed point

A133509 lists exponents for which 1 is the only positive fixed point of
the digit sum of a power. Its formula links the positive exponents in the
sequence to the zero entries of A046471, which counts fixed points above 1.
A046000 records the largest fixed point. Hasler's comment of June 12, 2026,
proposes an upper bound for that quantity.

*References:* [A133509](https://oeis.org/A133509), [A046471](https://oeis.org/A046471),
[A046000](https://oeis.org/A046000).
-/

@[expose] public section

namespace OeisA133509

/-- The membership predicate for the sequence, including exponent zero. -/
def exponents : Set ℕ :=
  {k | ∀ m : ℕ, 0 < m → (Nat.digits 10 (m ^ k)).sum = m → m = 1}

/-- The set counted by A046471 at positive exponents. -/
def nontrivialRoots (k : ℕ) : Set ℕ :=
  {m | 1 < m ∧ (Nat.digits 10 (m ^ k)).sum = m}

@[category API, AMS 11]
theorem mem_iff_roots_empty (k : ℕ) : k ∈ exponents ↔ nontrivialRoots k = ∅ := by
  constructor
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro m ⟨hm, he⟩
    have := h m (by omega) he
    omega
  · intro h m hm he
    by_contra! hn
    have hmem : m ∈ nontrivialRoots k := ⟨by omega, he⟩
    rw [h] at hmem
    exact hmem

@[category test, AMS 11]
theorem zero_mem : 0 ∈ exponents := by
  intro m _ h
  have e : (Nat.digits 10 1).sum = 1 := by decide
  simpa only [pow_zero, e] using h.symm

@[category test, AMS 11]
theorem one_notMem : 1 ∉ exponents := by
  intro h
  have := h 2 (by decide) (by decide)
  omega

/-- A133509 also lists the exponents at which A046000 equals one. -/
@[category API, AMS 11]
theorem mem_iff_one_greatest (k : ℕ) :
    k ∈ exponents ↔ IsGreatest {m : ℕ | 0 < m ∧ (Nat.digits 10 (m ^ k)).sum = m} 1 := by
  constructor
  · intro h
    refine ⟨⟨by decide, by simp only [one_pow]; decide⟩, ?_⟩
    intro m hm
    exact (h m hm.1 hm.2).le
  · intro h m hm he
    have := h.2 (show m ∈ {x : ℕ | 0 < x ∧ (Nat.digits 10 (x ^ k)).sum = x} from ⟨hm, he⟩)
    omega

/-- Hasler's proposed upper bound in the A046000 comments, expressed for every fixed
point so that it also bounds the greatest one. Here log is the natural logarithm. -/
@[category research open, AMS 11]
theorem hasler_upper_bound (k m : ℕ) (hm : 0 < m) (h : (Nat.digits 10 (m ^ k)).sum = m) :
    (m : ℝ) < (5 + (27 / 10 : ℝ) * Real.log ((k : ℝ) + 1)) * ((k : ℝ) + 1) := by
  sorry

end OeisA133509
