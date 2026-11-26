import DigitSumPowers.Basic
import Mathlib.Data.Nat.Prime.Infinite

namespace DigitSumPowers

theorem modThree {b c n k : ℕ} (hb : 2 ≤ b) (hm : 3 ∣ b-1) (hc : c % 3 = 1)
    (hk : 1 ≤ k) : wt b (n^k) ≠ n+c := by
  intro h
  have hb' : b % 3 = 1 := by omega
  have E := Nat.modEq_digits_sum 3 b hb' (n^k)
  change n^k % 3 = wt b (n^k) % 3 at E
  rw [h, Nat.add_mod, hc] at E
  have hn := Nat.mod_lt n (by decide : 0 < 3)
  rcases show n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 by omega with h0 | h1 | h2
  · rw [Nat.pow_mod, h0, zero_pow (by omega)] at E
    omega
  · rw [Nat.pow_mod, h1, one_pow] at E
    omega
  · have hd : 3 ∣ n^k := by rw [Nat.dvd_iff_mod_eq_zero]; omega
    have := Nat.prime_three.dvd_of_dvd_pow hd
    omega

private theorem quadMod {m n : ℕ} (hn : 2 ≤ n) :
    n^2 ≡ n+2 [MOD m] ↔ m ∣ (n-2)*(n+1) := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' (by nlinarith)]
  have h : (x+2)^2 = x*(x+2+1)+(x+2+2) := by ring
  rw [h, Nat.add_sub_cancel, show x+2-2 = x by omega]

theorem oneDigit {b n : ℕ} (hb : 5 ≤ b) (hn : 1 ≤ n) (hlt : n < b) :
    wt b (n^2) = n+2 ↔ 2 ≤ n ∧ n ≤ b-2 ∧ b-1 ∣ (n-2)*(n+1) := by
  have hbase : 1 < b := by omega
  have baseMod : b % (b-1) = 1 := by
    conv_lhs => lhs; rw [show b = 1+(b-1) by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  constructor
  · intro h
    have htwo : 2 ≤ n := by
      by_contra! h'
      have e : n=1 := by omega
      simp [e, digit (b := b) (show 1 < b by omega)] at h
    have hupper : n ≤ b-2 := by
      by_contra! h'
      have e : b = n+1 := by omega
      have val : n^2 = 1+b^1*(n-1) := by
        obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le' hn
        subst b
        simp; ring
      rw [val, split hbase (by simpa), digit hbase, digit (by omega : n-1 < b)] at h
      omega
    refine ⟨htwo, hupper, (quadMod htwo).1 ?_⟩
    simpa only [← h] using Nat.modEq_digits_sum (b-1) b baseMod (n^2)
  · rintro ⟨htwo, hupper, t, ht⟩
    have hbal : n^2 = (b-1)*t+(n+2) := by
      rw [← ht]
      obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le' htwo
      simp; ring
    have hlo : t ≤ n := by
      have hle : (n-2)*(n+1) ≤ (b-1)*n := by
        rw [mul_comm]; gcongr <;> omega
      rw [ht] at hle
      exact Nat.le_of_mul_le_mul_left hle (by omega)
    have htlt : t < b := by omega
    have hrem : n+2-t < b := by
      by_contra! h'
      have ez : t = 0 := by omega
      rw [ez, mul_zero] at ht
      rcases Nat.mul_eq_zero.mp ht with h | h <;> omega
    have val : n^2 = (n+2-t)+b^1*t := by
      have eq1 : (b-1)*t+t = b*t := by rw [← Nat.succ_mul]; congr 1; omega
      rw [pow_one]; omega
    rw [val, split hbase (by simpa using hrem), digit hrem, digit htlt]
    omega

private theorem manyResidues (M : ℕ) :
    ∃ m : ℕ, 4 ≤ m ∧ ∃ S : Finset ℕ, M ≤ S.card ∧
      ∀ n ∈ S, 2 ≤ n ∧ n < m ∧ n^2 ≡ n+2 [MOD m] := by
  induction M with
  | zero => exact ⟨5, by decide, ∅, by simp, by simp⟩
  | succ M ih =>
    obtain ⟨m, hm, S, hc, hS⟩ := ih
    obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (m+1)
    have cp : m.Coprime p := (hprime.coprime_iff_not_dvd.2 (fun h => by
      have := Nat.le_of_dvd (by omega : 0 < m) h; omega)).symm
    let f (n : ℕ) : ℕ := Nat.chineseRemainder cp n (p-1)
    have fm (n) : f n ≡ n [MOD m] := (Nat.chineseRemainder cp n (p-1)).property.1
    have fp (n) : f n ≡ p-1 [MOD p] := (Nat.chineseRemainder cp n (p-1)).property.2
    have low (n) : p-1 ≤ f n := by
      have h := fp n
      change f n % p = (p-1)%p at h
      rw [Nat.mod_eq_of_lt (show p-1<p by omega)] at h
      have := Nat.mod_le (f n) p
      omega
    have inj : Set.InjOn f ↑S := by
      intro x hx y hy h
      have E := (fm x).symm.trans (h ▸ fm y)
      exact E.eq_of_lt_of_lt (hS x hx).2.1 (hS y hy).2.1
    have fresh : 2 ∉ S.image f := by
      intro h
      obtain ⟨x, _, e⟩ := Finset.mem_image.mp h
      have := low x
      omega
    refine ⟨m*p, by nlinarith, insert 2 (S.image f), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem fresh, Finset.card_image_of_injOn inj]
      omega
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact ⟨le_rfl, by nlinarith, by rfl⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have hmin := low x
      refine ⟨by omega, Nat.chineseRemainder_lt_mul cp x (p-1) (by omega) (by omega), ?_⟩
      apply (Nat.modEq_and_modEq_iff_modEq_mul cp).mp
      constructor
      · exact ((fm x).pow 2).trans (((hS x hx).2.2).trans ((fm x).add_right 2).symm)
      · have h : (p-1)^2 ≡ (p-1)+2 [MOD p] := by
          rw [quadMod (by omega), show p-1+1=p by omega]
          exact dvd_mul_left p _
        exact ((fp x).pow 2).trans (h.trans ((fp x).add_right 2).symm)

theorem manyOneDigit (M : ℕ) :
    ∃ b : ℕ, 5 ≤ b ∧ M ≤ ((Finset.Ico 1 b).filter fun n => wt b (n^2) = n+2).card := by
  obtain ⟨m, hm, S, hM, hS⟩ := manyResidues M
  refine ⟨m+1, by omega, hM.trans (Finset.card_le_card ?_)⟩
  intro n hn
  obtain ⟨hl, hu, he⟩ := hS n hn
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, (oneDigit (by omega) (by omega) (by omega)).2 ?_⟩
  exact ⟨hl, by omega, by simpa using (quadMod hl).1 he⟩

end DigitSumPowers
