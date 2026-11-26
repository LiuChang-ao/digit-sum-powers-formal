import DigitSumPowers.Uniform
import DigitSumPowers.Small
import DigitSumPowers.TernarySeeds
import DigitSumPowers.Families
import DigitSumPowers.Blocks
import DigitSumPowers.Shift

theorem hls_splice :
    ∀ (q u v k r : ℕ), 2 ≤ q → ¬ q ∣ v →
    (Nat.digits q u).sum + (Nat.digits q v).sum = k →
    (Nat.digits q (u ^ 2)).sum + (Nat.digits q (2 * u * v)).sum + (Nat.digits q (v ^ 2)).sum = k →
    max (v ^ 2) (2 * u * v) < q ^ r →
    ¬ q ∣ u * q ^ r + v ∧ (Nat.digits q (u * q ^ r + v)).sum = k ∧
      (Nat.digits q ((u * q ^ r + v) ^ 2)).sum = k := @DigitSumPowers.splice

theorem hls_uniform_family :
    ∀ (q s : ℕ), 5 ≤ q → 27 ≤ s →
    let u := q ^ 13 - (q - 1) * q ^ 7 - 1
    let n := u * (q ^ s + 1)
    ¬ q ∣ n ∧ (Nat.digits q n).sum = 24 * (q - 1) ∧ (Nat.digits q (n ^ 2)).sum = 24 * (q - 1) := @DigitSumPowers.uniformFamily

theorem hls_uniform_infinite :
    ∀ q : ℕ, 5 ≤ q →
    Set.Infinite {n : ℕ | ¬ q ∣ n ∧ (Nat.digits q n).sum = 24 * (q - 1) ∧
      (Nat.digits q (n ^ 2)).sum = 24 * (q - 1)} := @DigitSumPowers.uniformInfinite

theorem ternary_infinite :
    ∀ k : ℕ, (k = 17 ∨ k = 21 ∨ k = 22 ∨ 24 ≤ k ∧ k ≤ 187) →
    Set.Infinite {n : ℕ | ¬ 3 ∣ n ∧ (Nat.digits 3 n).sum = k ∧ (Nat.digits 3 (n ^ 2)).sum = k} := by
  intro k hk
  apply DigitSumPowers.ternarySeeds
  omega

theorem ternary_weight_one :
    {n : ℕ | ¬ 3 ∣ n ∧ (Nat.digits 3 n).sum = 1 ∧ (Nat.digits 3 (n ^ 2)).sum = 1} = {1} := DigitSumPowers.smallOne

theorem ternary_weight_two :
    {n : ℕ | ¬ 3 ∣ n ∧ (Nat.digits 3 n).sum = 2 ∧ (Nat.digits 3 (n ^ 2)).sum = 2} = {2} := DigitSumPowers.smallTwo

theorem ternary_weight_three :
    ∀ n : ℕ, (Nat.digits 3 n).sum = 3 → (Nat.digits 3 (n ^ 2)).sum ≠ 3 := DigitSumPowers.smallThree

theorem dudeney_families :
    ∀ s k : ℕ, 2 ≤ s → 2 ≤ k → (3 ≤ s ∨ 3 ≤ k) →
    let b := s ^ k - s - k + 1
    let n := s ^ k - k
    let b' := s ^ k - s + 1
    4 ≤ b ∧ (Nat.digits b (n ^ k)).sum = n + k ∧ (Nat.digits b' ((s ^ k) ^ k)).sum = s ^ k := @DigitSumPowers.families

theorem block_classification :
    ∀ b r k a c : ℕ, 2 ≤ b → 2 ≤ r → 2 ≤ k → 1 ≤ a → 1 ≤ c →
    (∀ j ≤ k, k.choose j * a ^ j * c ^ (k - j) < b ^ r) →
    (a * b ^ r + c ≤ (Nat.digits b ((a * b ^ r + c) ^ k)).sum ↔
     (b = 2 ∧ r = 2 ∧ k = 3 ∧ a = 1 ∧ c = 1) ∨ (b = 6 ∧ r = 2 ∧ k = 7 ∧ a = 1 ∧ c = 1)) := @DigitSumPowers.blocks

theorem block_values :
    (Nat.digits 2 (5 ^ 3)).sum = 6 ∧ (Nat.digits 6 (37 ^ 7)).sum = 38 := by decide

theorem mod_three_sieve :
    ∀ b c n k : ℕ, 2 ≤ b → 3 ∣ b - 1 → c % 3 = 1 → 1 ≤ k →
    (Nat.digits b (n ^ k)).sum ≠ n + c := @DigitSumPowers.modThree

theorem one_digit_square :
    ∀ b n : ℕ, 5 ≤ b → 1 ≤ n → n < b →
    ((Nat.digits b (n ^ 2)).sum = n + 2 ↔ 2 ≤ n ∧ n ≤ b - 2 ∧ b - 1 ∣ (n - 2) * (n + 1)) := @DigitSumPowers.oneDigit

theorem one_digit_unbounded :
    ∀ M : ℕ, ∃ b : ℕ, 5 ≤ b ∧
    M ≤ ((Finset.Ico 1 b).filter fun n => (Nat.digits b (n ^ 2)).sum = n + 2).card := DigitSumPowers.manyOneDigit

theorem block_candidate_count :
    Set.ncard {t : ℕ × ℕ × ℕ | 2 ≤ t.1 ∧ 2 ≤ t.2.1 ∧ 2 ≤ t.2.2 ∧ t.2.2.choose (t.2.2 / 2) < t.1 ^ t.2.1 ∧
      t.1 ^ t.2.1 + 1 ≤ t.2.1 * (t.1 - 1) * (t.2.2 + 1)} = 69 := DigitSumPowers.candidateCount

theorem block_candidate_bounds :
    ∀ b r k : ℕ, 2 ≤ b → 2 ≤ r → 2 ≤ k → k.choose (k / 2) < b ^ r →
    b ^ r + 1 ≤ r * (b - 1) * (k + 1) → b ≤ 22 ∧ r ≤ 5 ∧ (r = 5 → b = 2 ∧ k = 6) := @DigitSumPowers.candidateBounds
