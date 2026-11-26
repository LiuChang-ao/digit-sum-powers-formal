import DigitSumPowers.Basic

namespace DigitSumPowers

set_option maxHeartbeats 2000000 in
theorem uniformSeed {q : ℕ} (hq : 5 ≤ q) :
    let u := q^13-(q-1)*q^7-1
    0 < u ∧ ¬q ∣ u ∧ wt q u = 12*(q-1) ∧ wt q (u^2) = 8*(q-1) ∧
      wt q (2*u^2) = 8*(q-1) ∧ max (u^2) (2*u*u) < q^27 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hq
  let b := t+5
  let l : List ℕ := [(t+4),(t+4),(t+4),(t+4),(t+4),(t+4),(t+4),0,(t+4),(t+4),(t+4),(t+4),(t+4)]
  let m : List ℕ := [1,0,0,0,0,0,0,(t+3),1,0,0,0,0,(t+3),0,(t+3),0,0,0,0,2,(t+3),(t+4),(t+4),(t+4),(t+4)]
  let p : List ℕ := [2,0,0,0,0,0,0,(t+1),3,0,0,0,0,(t+1),1,(t+1),1,0,0,0,4,(t+1),(t+4),(t+4),(t+4),(t+4),1]
  let u := Nat.ofDigits b l
  have hb : 1 < b := by dsimp [b]; omega
  have hm1 : b-1 = t+4 := by rfl
  have hid : u + (b-1)*b^7 + 1 = b^13 := by
    simp only [hm1, u, l, Nat.ofDigits_cons, Nat.ofDigits_nil, b]
    ring
  have hm : Nat.ofDigits b m = u^2 := by
    simp only [u, l, m, Nat.ofDigits_cons, Nat.ofDigits_nil, b]
    ring
  have hp : Nat.ofDigits b p = 2*u^2 := by
    simp only [u, l, p, Nat.ofDigits_cons, Nat.ofDigits_nil, b]
    ring
  change let x := b^13-(b-1)*b^7-1; _
  have hid' : b^13-(b-1)*b^7-1 = u := by omega
  dsimp only
  rw [hid']
  have hmod : u % b = t+4 := by
    rw [show u = Nat.ofDigits b l by rfl, Nat.ofDigits_mod_eq_head!]
    exact Nat.mod_eq_of_lt (show t+4<t+5 by omega)
  have hn : ¬ b ∣ u := by rw [Nat.dvd_iff_mod_eq_zero, hmod]; omega
  have validP : ∀ x ∈ p, x < b := by simp [p, b]
  have hbound := Nat.ofDigits_lt_base_pow_length hb validP
  change Nat.ofDigits b p < b^27 at hbound
  rw [hp] at hbound
  refine ⟨by by_contra! hz; exact hn (by simp [show u = 0 by omega]), hn, ?_, ?_, ?_, ?_⟩
  · rw [show u = Nat.ofDigits b l by rfl, value_weight hb, hm1]
    · simp [l]; omega
    · simp [l, b]
  · rw [← hm, value_weight hb, hm1]
    · simp [m]; omega
    · simp [m, b]
  · rw [← hp, value_weight hb, hm1]
    · simp [p]; omega
    · simp [p, b]
  · exact max_lt (lt_of_le_of_lt (by omega) hbound) (by simpa only [mul_assoc, ←sq] using hbound)

theorem uniformFamily {q s : ℕ} (hq : 5 ≤ q) (hs : 27 ≤ s) :
    let u := q^13-(q-1)*q^7-1
    let n := u*(q^s+1)
    ¬ q ∣ n ∧ wt q n = 24*(q-1) ∧ wt q (n^2) = 24*(q-1) := by
  obtain ⟨_, hv, h1, h2, h3, hl⟩ := uniformSeed hq
  let u := q^13-(q-1)*q^7-1
  change ¬ q ∣ u*(q^s+1) ∧ _
  rw [mul_add, mul_one]
  apply splice (by omega) hv (by omega) _ (hl.trans_le (Nat.pow_le_pow_right (by omega) hs))
  change wt q (u^2) + wt q (2*u*u) + wt q (u^2) = _
  rw [show 2*u*u = 2*u^2 by ring, h2, h3]
  omega

theorem uniformInfinite {q : ℕ} (hq : 5 ≤ q) :
    {n : ℕ | ¬q ∣ n ∧ wt q n = 24*(q-1) ∧ wt q (n^2) = 24*(q-1)}.Infinite := by
  obtain ⟨hu, hv, h1, h2, h3, _⟩ := uniformSeed hq
  apply infinitely (by omega) hu hv (by omega)
  rw [show ∀ u : ℕ, 2*u*u = 2*u^2 by intro u; ring]
  omega

end DigitSumPowers
