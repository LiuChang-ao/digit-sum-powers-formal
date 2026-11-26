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
# Equal binary weights of an odd integer and its square

Aloui, Jamet, Kaneko, Kopecki, Popoli and Stoll prove finiteness at
weights 9, 10 and 11. Their Conjecture 1 addresses the two remaining weights.

*Reference:* [On the binary digits of n and n²](https://arxiv.org/abs/2203.05451)
-/

@[expose] public section

namespace Arxiv.«2203.05451»

/-- Conjecture 1. At each of the two specified weights, only finitely many odd
natural numbers have that weight both before and after squaring. -/
@[category research open, AMS 11]
theorem conjecture_one (k : ℕ) (hk : k = 14 ∨ k = 15) :
    Set.Finite {n : ℕ | Odd n ∧ (Nat.digits 2 n).sum = k ∧
      (Nat.digits 2 (n ^ 2)).sum = k} := by
  sorry

end Arxiv.«2203.05451»
