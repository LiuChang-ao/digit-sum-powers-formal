import DigitSumPowers.Basic

namespace DigitSumPowers

/-- Coefficients after multiplication by X+d, with the previous coefficient in hand. -/
private def step (d : ℕ) : ℕ → List ℕ → List ℕ
  | prev, [] => [prev]
  | prev, x::xs => (prev+d*x) :: step d x xs

private theorem stepEval (d b prev : ℕ) (xs : List ℕ) :
    Nat.ofDigits b (step d prev xs) = prev + (b+d)*Nat.ofDigits b xs := by
  induction xs generalizing prev with
  | nil => simp [step]
  | cons x xs ih => simp only [step, Nat.ofDigits_cons, ih]; ring

private theorem stepBound {d prev m : ℕ} (hp : prev ≤ m) {xs : List ℕ}
    (h : ∀ x ∈ xs, x ≤ m) : ∀ y ∈ step d prev xs, y ≤ (d+1)*m := by
  induction xs generalizing prev with
  | nil => simpa [step] using (show prev ≤ (d+1)*m by nlinarith)
  | cons x xs ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | ht
    · have hx := h x (by simp)
      nlinarith [Nat.mul_le_mul_left d hx]
    · exact ih (h x (by simp)) (fun z hz => h z (by simp [hz])) y ht

private def coefficients (d : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | k+1 => step d 0 (coefficients d k)

private theorem coeffEval (b d k : ℕ) : Nat.ofDigits b (coefficients d k) = (b+d)^k := by
  induction k with
  | zero => simp [coefficients]
  | succ k ih => simp [coefficients, stepEval, ih, pow_succ, mul_comm]

private theorem nextBound {d k : ℕ} (hd : 1 ≤ d)
    (h : ∀ x ∈ coefficients d k, x+(d+1)+k ≤ (d+1)^k) :
    ∀ x ∈ coefficients d (k+1), x+(d+1)+(k+1) ≤ (d+1)^(k+1) := by
  let m := (d+1)^k - ((d+1)+k)
  have hp : d+1+k ≤ (d+1)^k := by
    cases E : coefficients d k with
    | nil =>
      have e := coeffEval 1 d k
      rw [E] at e
      simp only [Nat.ofDigits_nil] at e
      have : 0 < (1+d)^k := by positivity
      omega
    | cons v vs => have := h v (by simp [E]); omega
  have hm : m+(d+1+k)=(d+1)^k := by dsimp [m]; omega
  have hxs : ∀ x ∈ coefficients d k, x ≤ m := by intro x hx; specialize h x hx; dsimp [m]; omega
  intro x hx
  have hle := stepBound (d:=d) (Nat.zero_le m) hxs x hx
  rw [pow_succ, ←hm]
  nlinarith

private theorem coeffBound {d k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k) (H : 2 ≤ d ∨ 3 ≤ k) :
    ∀ x ∈ coefficients d k, x+(d+1)+k ≤ (d+1)^k := by
  by_cases hh : 2 ≤ d
  · clear H
    induction k, hk using Nat.le_induction with
    | base =>
      intro x hx
      simp [coefficients, step] at hx
      rcases hx with rfl | rfl | rfl <;> nlinarith [Nat.mul_le_mul_right d hh]
    | succ k hk ih => exact nextBound hd ih
  · have he : d=1 := by omega
    subst d
    have hk' : 3 ≤ k := by omega
    clear hk H
    induction k, hk' using Nat.le_induction with
    | base => decide
    | succ k hk ih => exact nextBound (by decide) ih

theorem families {s k : ℕ} (hs : 2 ≤ s) (hk : 2 ≤ k) (he : 3 ≤ s ∨ 3 ≤ k) :
    let b := s^k-s-k+1
    let n := s^k-k
    let c := s^k-s+1
    4 ≤ b ∧ wt b (n^k) = n+k ∧ wt c ((s^k)^k) = s^k := by
  let d := s-1
  have hs' : d+1=s := by dsimp [d]; omega
  have hd : 1≤d := by omega
  have hbnd := coeffBound (d:=d) hd hk (by omega : 2≤d ∨ 3≤k)
  have grow (j : ℕ) (hj : s+j+3 ≤ s^j) (hjk : j≤k) : s+k+3 ≤ s^k := by
    clear hbnd he hk
    induction k, hjk using Nat.le_induction with
    | base => exact hj
    | succ i _ ih =>
      rw [pow_succ]
      nlinarith [Nat.mul_le_mul_left (s^i) hs]
  have hsk : s+k+3 ≤ s^k := by
    rcases he with h | h
    · exact grow 2 (by nlinarith [Nat.mul_le_mul_right s h]) hk
    · apply grow 3 _ h
      have t := Nat.mul_le_mul_right s hs
      have t' := Nat.mul_le_mul_left (s^2) hs
      nlinarith
  let b := s^k-s-k+1
  let c := s^k-s+1
  have hb : 4 ≤ b := by dsimp [b]; omega
  have hc : b ≤ c := by dsimp [b,c]; omega
  have eval (t : ℕ) (ht : b ≤ t) : wt t ((t+d)^k) = s^k := by
    rw [← coeffEval, value_weight (by omega), ← Nat.ofDigits_one, coeffEval, add_comm 1, hs']
    intro z hz
    have hzsum := hbnd z hz
    rw [hs'] at hzsum
    dsimp [b] at ht
    omega
  have e1 : b+d=s^k-k := by dsimp [b]; omega
  have e2 : c+d=s^k := by dsimp [c]; omega
  exact ⟨hb, by simpa only [e1, Nat.sub_add_cancel (by omega : k ≤ s^k)] using eval b le_rfl,
    by simpa only [e2] using eval c hc⟩

end DigitSumPowers
