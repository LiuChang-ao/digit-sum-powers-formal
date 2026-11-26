import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Digits.Div
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic

namespace DigitSumPowers

abbrev wt (b n : ℕ) := (Nat.digits b n).sum

theorem value_weight {b : ℕ} (hb : 1 < b) (xs : List ℕ) (h : ∀ x ∈ xs, x < b) :
    wt b (Nat.ofDigits b xs) = xs.sum :=
  Nat.sum_digits_ofDigits_eq_sum hb ⟨rfl, h⟩

theorem digit {b d : ℕ} (hd : d < b) : wt b d = d := by
  by_cases h : d = 0
  · simp [h, wt]
  · simp [wt, Nat.digits_of_lt b d h hd]

theorem split {b r x : ℕ} (hb : 1 < b) (hx : x < b^r) (y : ℕ) :
    wt b (x + b^r*y) = wt b x + wt b y := by
  by_cases hy : y = 0
  · simp [hy, wt]
  have hl := (Nat.digits_length_le_iff hb x).2 hx
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hl
  rw [ht]
  unfold wt
  rw [← Nat.digits_append_zeroes_append_digits hb (Nat.pos_of_ne_zero hy)]
  simp

theorem splice {q u v k r : ℕ} (hq : 2 ≤ q) (hv : ¬q ∣ v)
    (hs : wt q u + wt q v = k) (ht : wt q (u^2) + wt q (2*u*v) + wt q (v^2) = k)
    (hr : max (v^2) (2*u*v) < q^r) :
    ¬ q ∣ u*q^r+v ∧ wt q (u*q^r+v) = k ∧ wt q ((u*q^r+v)^2) = k := by
  have hpos : 0 < v := by by_contra! h; exact hv (by simp [show v = 0 by omega])
  have hv2 : v^2 < q^r := lt_of_le_of_lt (le_max_left ..) hr
  have huv : 2*u*v < q^r := lt_of_le_of_lt (le_max_right ..) hr
  have hv' : v < q^r := by nlinarith [Nat.one_le_pow 2 v hpos]
  have hpow : q ∣ q^r := by
    cases r with
    | zero => simp_all
    | succ r => exact dvd_pow_self _ (by omega)
  refine ⟨fun h => hv ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hpow u)).mpr h), ?_, ?_⟩
  · rw [show u*q^r+v = v+q^r*u by ring, split hq hv']
    omega
  · rw [show (u*q^r+v)^2 = v^2+q^r*(2*u*v+q^r*u^2) by ring,
        split hq hv2, split hq huv]
    omega

theorem infinitely {q u v k : ℕ} (hq : 2 ≤ q) (hu : 0 < u) (hv : ¬ q ∣ v)
    (hs : wt q u + wt q v = k) (ht : wt q (u^2)+wt q (2*u*v)+wt q (v^2)=k) :
    {n : ℕ | ¬ q ∣ n ∧ wt q n = k ∧ wt q (n^2) = k}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro bound
  let r := max bound (max (v^2) (2*u*v))
  have hr : max bound (max (v^2) (2*u*v)) < q^r := Nat.lt_pow_self hq
  have H := splice hq hv hs ht ((le_max_right ..).trans_lt hr)
  refine ⟨u*q^r+v, H, ?_⟩
  nlinarith [(le_max_left bound (max (v^2) (2*u*v))).trans_lt hr,
    Nat.mul_le_mul_right (q^r) hu]

end DigitSumPowers
