import DigitSumPowers.Checksum
import Mathlib.Data.Nat.Choose.Sum

namespace DigitSumPowers
open Finset

private theorem lengthBound {b t n : ℕ} (hb : 2≤b) (h : n < b^t) :
    wt b n ≤ t*(b-1) := by
  have hl := (Nat.digits_length_le_iff hb n).2 h
  have bound (xs : List ℕ) (hx : ∀ x ∈ xs, x < b) : xs.sum ≤ xs.length*(b-1) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have h1 := hx x (by simp)
      have h2 := ih (fun z hz => hx z (by simp [hz]))
      simp only [List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  exact (bound _ (fun _ hx => Nat.digits_lt_base hb hx)).trans (Nat.mul_le_mul_right _ hl)

private theorem blockSize {B a c k : ℕ} (hB : 0<B)
    (H : ∀ j ≤ k, k.choose j*a^j*c^(k-j)<B) : (a*B+c)^k < B^(k+1) := by
  have geom (t : ℕ) : (∑ j ∈ range t, (B-1)*B^j)+1 = B^t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ, pow_succ]
      have E : (B-1)*B^t+B^t=B*B^t := by rw [←Nat.succ_mul]; congr 1; omega
      rw [mul_comm (B^t)]
      omega
  calc
    (a*B+c)^k = ∑ j ∈ range (k+1), k.choose j*a^j*c^(k-j)*B^j := by
      rw [add_pow]
      apply sum_congr rfl
      intro j _
      rw [mul_pow]; simp only [Nat.cast_id]; ring
    _ ≤ ∑ j ∈ range (k+1), (B-1)*B^j := by
      apply sum_le_sum
      intro j hj
      have := H j (by simpa using mem_range.mp hj)
      gcongr; omega
    _ < B^(k+1) := by have := geom (k+1); omega

private theorem squareWidth {b r : ℕ} (hb : 2 ≤ b) (hr : 2 ≤ r) :
    r^2*(b-1)^2 ≤ 4*b^r := by
  have hd : (b-1)^2 ≤ b^2 := by gcongr; omega
  by_cases h : r=2
  · subst r; norm_num; omega
  have h3 : 3 ≤ r := by omega
  clear hr h
  induction r, h3 using Nat.le_induction with
  | base =>
    by_cases e : b=2
    · subst b; decide
    · have := Nat.mul_le_mul_right (b^2) (show 3 ≤ b by omega)
      nlinarith [show b^2*b=b^3 by ring]
  | succ r hr ih =>
    have hstep : (r+1)^2 ≤ 2*r^2 := by nlinarith [Nat.mul_self_le_mul_self hr]
    calc
      (r+1)^2*(b-1)^2 ≤ (2*r^2)*(b-1)^2 := Nat.mul_le_mul_right _ hstep
      _ = 2*(r^2*(b-1)^2) := by ring
      _ ≤ 2*(4*b^r) := Nat.mul_le_mul_left _ ih
      _ ≤ 4*b^(r+1) := by rw [pow_succ]; nlinarith [Nat.mul_le_mul_right (b^r) hb]

private theorem exponential (k : ℕ) (hk : 16 ≤ k) : 4*(k+1)^3 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2]
    nlinarith [show k^2*16≤k^3 by nlinarith [Nat.mul_le_mul_left (k^2) hk],
      show 256≤k^2 by nlinarith [Nat.mul_self_le_mul_self hk]]

private theorem candidateBox {b r k : ℕ} (hb : 2≤b) (hr : 2≤r)
    (hcentral : k.choose (k/2) < b^r) (hBbound : b^r+1 ≤ r*(b-1)*(k+1)) :
    b<33 ∧ r<11 ∧ k<16 ∧ b^r<1024 := by
  let B := b^r
  change B+1 ≤ _ at hBbound
  have hB : 0<B := by dsimp [B]; positivity
  have hpow : 2^k ≤ (k+1)*B := by
    rw [← Nat.sum_range_choose]
    calc
      _ ≤ ∑ _j ∈ range (k+1), B := sum_le_sum fun j _ => ((Nat.choose_le_middle j k).trans_lt hcentral).le
      _ = _ := by simp
  have hwidth := squareWidth hb hr
  change r^2*(b-1)^2 ≤ 4*B at hwidth
  have hsmall : B < 4*(k+1)^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=B)
    calc
      B*B < (r*(b-1)*(k+1))^2 := by
        rw [sq]; exact Nat.mul_self_lt_mul_self (by omega)
      _ = (r^2*(b-1)^2)*(k+1)^2 := by ring
      _ ≤ (4*B)*(k+1)^2 := Nat.mul_le_mul_right _ hwidth
      _ = _ := by ring
  have hlk : k<16 := by
    by_contra! e
    have hh := exponential k e
    have hx := Nat.mul_lt_mul_of_pos_left hsmall (show 0<k+1 by omega)
    nlinarith [show (k+1)*(4*(k+1)^2)=4*(k+1)^3 by ring]
  have hBsmall : B<1024 := by
    have e := Nat.pow_le_pow_left (show k+1≤16 by omega) 2
    norm_num at e; omega
  have hlb : b<33 := by
    have he := Nat.pow_le_pow_right (by omega : 0<b) hr
    change b^2 ≤ B at he
    by_contra! ht
    nlinarith [Nat.mul_self_le_mul_self ht]
  have hlr : r<11 := by
    by_contra! ht
    have he := (Nat.pow_le_pow_left hb 11).trans (Nat.pow_le_pow_right (by omega : 0<b) ht)
    change 2048 ≤ B at he; omega
  exact ⟨hlb,hlr,hlk,hBsmall⟩

set_option maxRecDepth 8192 in
private theorem boxCheck : ∀ (b : Fin 33) (r : Fin 11) (k : Fin 16),
    2 ≤ b.val → 2 ≤ r.val → 2 ≤ k.val → k.val.choose (k.val/2) < b.val^r.val →
    b.val^r.val+1 ≤ r.val*(b.val-1)*(k.val+1) →
    b.val ≤ 22 ∧ r.val ≤ 5 ∧ (r.val=5 → b.val=2 ∧ k.val=6) := by decide +kernel

theorem candidateBounds {b r k : ℕ} (hb : 2≤b) (hr : 2≤r) (hk : 2≤k)
    (hc : k.choose (k/2) < b^r) (hd : b^r+1 ≤ r*(b-1)*(k+1)) :
    b ≤ 22 ∧ r ≤ 5 ∧ (r=5 → b=2 ∧ k=6) := by
  obtain ⟨h1,h2,h3,_⟩ := candidateBox hb hr hc hd
  exact boxCheck ⟨b,h1⟩ ⟨r,h2⟩ ⟨k,h3⟩ hb hr hk hc hd

set_option maxRecDepth 8192 in
theorem candidateCount :
    Set.ncard {t : ℕ × ℕ × ℕ | 2≤t.1 ∧ 2≤t.2.1 ∧ 2≤t.2.2 ∧ t.2.2.choose (t.2.2/2) < t.1^t.2.1 ∧
      t.1^t.2.1+1 ≤ t.2.1*(t.1-1)*(t.2.2+1)} = 69 := by
  let T := ((Icc 2 22) ×ˢ (Icc 2 5) ×ˢ (Icc 2 15)).filter fun t : ℕ × ℕ × ℕ =>
    t.2.2.choose (t.2.2/2) < t.1^t.2.1 ∧ t.1^t.2.1+1 ≤ t.2.1*(t.1-1)*(t.2.2+1)
  suffices H : {t : ℕ × ℕ × ℕ | 2≤t.1 ∧ 2≤t.2.1 ∧ 2≤t.2.2 ∧ t.2.2.choose (t.2.2/2) < t.1^t.2.1 ∧
      t.1^t.2.1+1 ≤ t.2.1*(t.1-1)*(t.2.2+1)} = (T : Set _) by
    rw [H, Set.ncard_coe_finset]
    decide +kernel
  ext ⟨b,r,k⟩
  simp only [Set.mem_ofPred_eq, mem_coe, T, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨hb,hr,hk,hc,hd⟩
    obtain ⟨h1,h2,_⟩ := candidateBounds hb hr hk hc hd
    obtain ⟨_,_,h3,_⟩ := candidateBox hb hr hc hd
    exact ⟨⟨⟨hb,h1⟩,⟨⟨hr,h2⟩,⟨hk,by omega⟩⟩⟩,hc,hd⟩
  · rintro ⟨⟨⟨hb,_⟩,⟨⟨hr,_⟩,⟨hk,_⟩⟩⟩,hc,hd⟩
    exact ⟨hb,hr,hk,hc,hd⟩

private def Cases (b r k a c : ℕ) : Prop :=
  (b=2 ∧ r=2 ∧ k=3 ∧ a=1 ∧ c=1) ∨ (b=6 ∧ r=2 ∧ k=7 ∧ a=1 ∧ c=1)

private instance (b r k a c : ℕ) : Decidable (Cases b r k a c) := by unfold Cases; infer_instance

private def checkPair (b r k a c : ℕ) : Bool :=
  if 1≤a ∧ 1≤c ∧ a^k<b^r ∧ c^k<b^r ∧ a*b^r+c ≤ r*(b-1)*(k+1) then
    if (List.range (k+1)).all fun j => decide (k.choose j*a^j*c^(k-j) < b^r) then
      decide (a*b^r+c ≤ checksum b (r*(k+1)) ((a*b^r+c)^k) → Cases b r k a c)
    else true
  else true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem finiteCheck : ∀ (b : Fin 33) (r : Fin 11) (k : Fin 16),
    2 ≤ b.val → 2 ≤ r.val → 2 ≤ k.val → k.val.choose (k.val/2) < b.val^r.val →
    b.val^r.val+1 ≤ r.val*(b.val-1)*(k.val+1) →
    ∀ a c : Fin 33, checkPair b r k a c = true := by decide +kernel

theorem blocks {b r k a c : ℕ} (hb : 2≤b) (hr : 2≤r) (hk : 2≤k)
    (ha : 1≤a) (hc : 1≤c) (H : ∀ j ≤ k, k.choose j*a^j*c^(k-j)<b^r) :
    a*b^r+c ≤ wt b ((a*b^r+c)^k) ↔
      (b=2 ∧ r=2 ∧ k=3 ∧ a=1 ∧ c=1) ∨ (b=6 ∧ r=2 ∧ k=7 ∧ a=1 ∧ c=1) := by
  constructor
  · intro h
    let B := b^r
    have hB : 0<B := by dsimp [B]; positivity
    have hd := blockSize hB H
    have hd' : (a*b^r+c)^k < b^(r*(k+1)) := by simpa only [pow_mul, B] using hd
    have hbound := h.trans (lengthBound hb hd')
    have hsum : a*B+c ≤ r*(b-1)*(k+1) := by simpa only [B, Nat.mul_right_comm r] using hbound
    have hBbound : B+1 ≤ r*(b-1)*(k+1) := by nlinarith [Nat.mul_le_mul_right B ha]
    have hchosen (j : ℕ) (hj : j ≤ k) : k.choose j < B := by
      have h1 := Nat.one_le_pow j a ha
      have h2 := Nat.one_le_pow (k-j) c hc
      have h3 := Nat.mul_le_mul_left (k.choose j) h1
      have h4 := Nat.mul_le_mul_left (k.choose j*a^j) h2
      exact lt_of_le_of_lt (by simpa using h3.trans (by simpa using h4)) (H j hj)
    have hcentral := hchosen (k/2) (Nat.div_le_self ..)
    obtain ⟨hlb,hlr,hlk,hBsmall⟩ := candidateBox hb hr hcentral hBbound
    change B<1024 at hBsmall
    have ea : a^k<B := by simpa using H k le_rfl
    have ec : c^k<B := by simpa using H 0 (Nat.zero_le k)
    have cap (x : ℕ) (hx : 0<x) (he : x^k<B) : x<33 := by
      have hh := Nat.pow_le_pow_right hx hk
      by_contra! ht
      nlinarith [Nat.mul_self_le_mul_self ht]
    have cert := finiteCheck ⟨b,hlb⟩ ⟨r,hlr⟩ ⟨k,hlk⟩ hb hr hk hcentral hBbound
      ⟨a,cap a ha ea⟩ ⟨c,cap c hc ec⟩
    change checkPair b r k a c = true at cert
    have hall : ((List.range (k+1)).all fun j => decide (k.choose j*a^j*c^(k-j)<b^r)) = true := by
      simpa using H
    have guard : 1≤a ∧ 1≤c ∧ a^k<b^r ∧ c^k<b^r ∧ a*b^r+c≤r*(b-1)*(k+1) :=
      ⟨ha,hc,ea,ec,hsum⟩
    rw [checkPair, if_pos guard, if_pos hall, decide_eq_true_eq] at cert
    exact cert (by rwa [checksum_eq hb _ _ hd'])
  · rintro (⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩) <;> decide

end DigitSumPowers
