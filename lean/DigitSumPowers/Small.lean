import DigitSumPowers.Basic

namespace DigitSumPowers

/-- A partial ternary expansion with room up to position e and weight s. -/
private def Packed (n e s : ℕ) := n < 3^e ∧ wt 3 n = s

private theorem packZero : Packed 0 0 0 := by unfold Packed; decide

private theorem Packed.push {n e s f d : ℕ} (P : Packed n e s) (h : e ≤ f) (hd : d < 3) :
    Packed (n+d*3^f) (f+1) (s+d) := by
  have hn := P.1.trans_le (Nat.pow_le_pow_right (by decide : 0 < 3) h)
  constructor
  · rw [pow_succ]
    nlinarith [Nat.mul_le_mul_right (3^f) (show d+1 ≤ 3 by omega)]
  · rw [mul_comm d, split (by decide) hn, digit hd, P.2]

private theorem parts (n : ℕ) : wt 3 n = n%3 + wt 3 (n/3) := by
  by_cases h : n = 0
  · simp [h, wt]
  · simp [wt, Nat.digits_eq_cons_digits_div (by decide : 1 < 3) h]

private theorem weightZero (n : ℕ) (h : wt 3 n = 0) : n = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra hn
    have H := parts n
    have E := ih (n/3) (Nat.div_lt_self (by omega) (by decide)) (by omega)
    omega

private theorem weightOne (n : ℕ) (h : wt 3 n = 1) : ∃ a : ℕ, n=3^a := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn : 0 < n := by by_contra! h0; simp [show n=0 by omega, wt] at h
    have H := parts n
    by_cases hz : n%3 = 0
    · obtain ⟨a, ha⟩ := ih (n/3) (Nat.div_lt_self hn (by decide)) (by omega)
      exact ⟨a+1, by rw [pow_succ, ←ha]; omega⟩
    · have E := weightZero (n/3) (by omega)
      exact ⟨0, by simp; omega⟩

private theorem weightTwo (n : ℕ) (h : wt 3 n = 2) :
    (∃ a : ℕ, n=2*3^a) ∨ ∃ a b : ℕ, a<b ∧ n=3^a+3^b := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn : 0 < n := by by_contra! h0; simp [show n=0 by omega, wt] at h
    have H := parts n
    have hm := Nat.mod_lt n (by decide : 0 < 3)
    rcases show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega with e | e | e
    · rcases ih (n/3) (Nat.div_lt_self hn (by decide)) (by omega) with ⟨a, E⟩ | ⟨a,b,hab,E⟩
      · exact Or.inl ⟨a+1, by rw [pow_succ]; omega⟩
      · exact Or.inr ⟨a+1,b+1,by omega,by rw [pow_succ, pow_succ]; omega⟩
    · obtain ⟨a, E⟩ := weightOne (n/3) (by omega)
      exact Or.inr ⟨0,a+1,by omega,by rw [pow_zero, pow_succ]; omega⟩
    · have E := weightZero (n/3) (by omega)
      exact Or.inl ⟨0, by simp; omega⟩

private theorem twoOnes (a : ℕ) (ha : 0<a) : wt 3 ((1+3^a)^2) = 4 := by
  have P := packZero
    |>.push (f := 0) (d := 1) (by omega) (by decide)
    |>.push (f := a) (d := 2) (by omega) (by decide)
    |>.push (f := a + a) (d := 1) (by omega) (by decide)
  have V : (1+3^a)^2 = 0 + 1*3^(0) + 2*3^(a) + 1*3^(a+a) := by
    simp only [pow_add, pow_zero]; ring
  rw [V]
  exact P.2

private theorem doubleHigh (a : ℕ) (ha : 0<a) : wt 3 ((1+2*3^a)^2) = 5 := by
  by_cases e : a=1
  · subst a; decide
  have P := packZero
    |>.push (f := 0) (d := 1) (by omega) (by decide)
    |>.push (f := a) (d := 1) (by omega) (by decide)
    |>.push (f := a + 1) (d := 1) (by omega) (by decide)
    |>.push (f := a + a) (d := 1) (by omega) (by decide)
    |>.push (f := a + a + 1) (d := 1) (by omega) (by decide)
  have V : (1+2*3^a)^2 = 0 + 1*3^(0) + 1*3^(a) + 1*3^(a+1) + 1*3^(a+a) + 1*3^(a+a+1) := by
    simp only [pow_add, pow_one, pow_zero]; ring
  rw [V]
  exact P.2

private theorem doubleLow (a : ℕ) (ha : 0<a) : wt 3 ((2+3^a)^2) = 5 := by
  by_cases e : a=1
  · subst a; decide
  have P := packZero
    |>.push (f := 0) (d := 1) (by omega) (by decide)
    |>.push (f := 1) (d := 1) (by omega) (by decide)
    |>.push (f := a) (d := 1) (by omega) (by decide)
    |>.push (f := a + 1) (d := 1) (by omega) (by decide)
    |>.push (f := a + a) (d := 1) (by omega) (by decide)
  have V : (2+3^a)^2 = 0 + 1*3^(0) + 1*3^(1) + 1*3^(a) + 1*3^(a+1) + 1*3^(a+a) := by
    simp only [pow_add, pow_one, pow_zero]; ring
  rw [V]
  exact P.2

private theorem triple (a b : ℕ) (ha : 0<a) (hb : a<b) :
    wt 3 ((1+3^a+3^b)^2) ≠ 3 := by
  rcases lt_trichotomy b (a+a) with h | rfl | h
  · suffices wt 3 ((1+3^a+3^b)^2) = 9 by omega
    have P := packZero
      |>.push (f := 0) (d := 1) (by omega) (by decide)
      |>.push (f := a) (d := 2) (by omega) (by decide)
      |>.push (f := b) (d := 2) (by omega) (by decide)
      |>.push (f := a + a) (d := 1) (by omega) (by decide)
      |>.push (f := a + b) (d := 2) (by omega) (by decide)
      |>.push (f := b + b) (d := 1) (by omega) (by decide)
    have V : (1+3^a+3^b)^2 = 0 + 1*3^(0) + 2*3^(a) + 2*3^(b) + 1*3^(a+a) + 2*3^(a+b) + 1*3^(b+b) := by
      simp only [pow_add, pow_zero]; ring
    rw [V]
    exact P.2
  · by_cases e : a=1
    · subst a; decide
    suffices wt 3 ((1+3^a+3^(a+a))^2) = 7 by omega
    have P := packZero
      |>.push (f := 0) (d := 1) (by omega) (by decide)
      |>.push (f := a) (d := 2) (by omega) (by decide)
      |>.push (f := a + a + 1) (d := 1) (by omega) (by decide)
      |>.push (f := a + a + a) (d := 2) (by omega) (by decide)
      |>.push (f := a + a + a + a) (d := 1) (by omega) (by decide)
    have V : (1+3^a+3^(a+a))^2 = 0 + 1*3^(0) + 2*3^(a) + 1*3^(a+a+1) + 2*3^(a+a+a) + 1*3^(a+a+a+a) := by
      simp only [pow_add, pow_one, pow_zero]; ring
    rw [V]
    exact P.2
  · suffices wt 3 ((1+3^a+3^b)^2) = 9 by omega
    have P := packZero
      |>.push (f := 0) (d := 1) (by omega) (by decide)
      |>.push (f := a) (d := 2) (by omega) (by decide)
      |>.push (f := a + a) (d := 1) (by omega) (by decide)
      |>.push (f := b) (d := 2) (by omega) (by decide)
      |>.push (f := a + b) (d := 2) (by omega) (by decide)
      |>.push (f := b + b) (d := 1) (by omega) (by decide)
    have V : (1+3^a+3^b)^2 = 0 + 1*3^(0) + 2*3^(a) + 1*3^(a+a) + 2*3^(b) + 2*3^(a+b) + 1*3^(b+b) := by
      simp only [pow_add, pow_zero]; ring
    rw [V]
    exact P.2

theorem smallOne :
    {n : ℕ | ¬3 ∣ n ∧ wt 3 n = 1 ∧ wt 3 (n^2) = 1} = {1} := by
  ext n; change (_ ∧ _ ∧ _) ↔ n = 1
  constructor
  · rintro ⟨hn, h, _⟩
    obtain ⟨a, rfl⟩ := weightOne n h
    cases a with
    | zero => rfl
    | succ a => exact (hn (dvd_pow_self _ (by omega))).elim
  · rintro rfl; decide

theorem smallTwo :
    {n : ℕ | ¬3 ∣ n ∧ wt 3 n = 2 ∧ wt 3 (n^2) = 2} = {2} := by
  ext n; change (_ ∧ _ ∧ _) ↔ n = 2
  constructor
  · rintro ⟨hn, h, h2⟩
    have H := parts n
    have hm := Nat.mod_lt n (by decide : 0 < 3)
    have hz : n%3 ≠ 0 := by simpa only [Nat.dvd_iff_mod_eq_zero] using hn
    by_cases e : n%3 = 2
    · have E := weightZero (n/3) (by omega); omega
    · obtain ⟨a, ha⟩ := weightOne (n/3) (by omega)
      have E : n = 1+3^(a+1) := by rw [pow_succ]; omega
      rw [E, twoOnes _ (by omega)] at h2
      omega
  · rintro rfl; decide

theorem smallThree (n : ℕ) (h : wt 3 n = 3) : wt 3 (n^2) ≠ 3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn : 0<n := by by_contra! h0; simp [show n=0 by omega, wt] at h
    have H := parts n
    have hm := Nat.mod_lt n (by decide : 0 < 3)
    rcases show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega with e | e | e
    · have E : n=3*(n/3) := by omega
      have D : n^2=0+3^2*(n/3)^2 := by nth_rw 1 [E]; ring
      rw [D, split (by decide) (by decide)]
      simpa [wt] using ih (n/3) (Nat.div_lt_self hn (by decide)) (by omega)
    · rcases weightTwo (n/3) (by omega) with ⟨a, ha⟩ | ⟨a,b,hab,he⟩
      · have E : n=1+2*3^(a+1) := by rw [pow_succ]; omega
        rw [E, doubleHigh _ (by omega)]; decide
      · have E : n=1+3^(a+1)+3^(b+1) := by rw [pow_succ, pow_succ]; omega
        rw [E]; exact triple _ _ (by omega) (by omega)
    · obtain ⟨a, ha⟩ := weightOne (n/3) (by omega)
      have E : n=2+3^(a+1) := by rw [pow_succ]; omega
      rw [E, doubleLow _ (by omega)]; decide

end DigitSumPowers
