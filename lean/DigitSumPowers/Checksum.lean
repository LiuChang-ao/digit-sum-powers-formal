import DigitSumPowers.Basic

namespace DigitSumPowers

/-- Repeated division with a supplied digit budget. -/
def checksum (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, n => if n = 0 then 0 else n % b + checksum b t (n/b)

theorem checksum_eq {b : ℕ} (hb : 1 < b) (t n : ℕ) (h : n < b^t) :
    checksum b t n = wt b n := by
  induction t generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    simp [this, checksum, wt]
  | succ t ih =>
    by_cases h0 : n = 0
    · simp [h0, wt, checksum]
    · rw [checksum, if_neg h0, ih]
      · simp [wt, Nat.digits_eq_cons_digits_div hb h0]
      · exact (Nat.div_lt_iff_lt_mul (by omega)).2 (by simpa [pow_succ] using h)

end DigitSumPowers
