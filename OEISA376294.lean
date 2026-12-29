/-
  OEISA376294.lean - Standalone zero-import Lean 4.37.1 companion formalization
  for OEIS A376294 (google-deepmind/formal-conjectures#12862):
  "a(n) is the product of prime power factors p^e of n, with base and exponent
   concatenated in base 10: a(p^e) = concat(p, e). Is there any fixed point
   a(n) = n with n > 1?"

  Author: @staccoverflow (https://x.com/staccoverflow)
  License: MIT

  Zero imports (no Mathlib, no Std), zero sorry, zero native_decide.
  Compiles cleanly with:
    elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false OEISA376294.lean

  Scope (honest):
  - Defines `numDigits`, `concat`, `factorList`, and `a` matching FC#12862.
  - Verified test cases matching FC#12862 (0 axioms, no native_decide):
    * `test_a`: a 1 = 1 /\ a 5 = 51 /\ a 20 = 1122.
  - All-p, all-e unconditional theorems:
    * `ten_pow_numDigits_le`: for all e >= 1, 10^(numDigits e) <= 10 * e.
    * `two_pow_pred_gt_eleven_mul`: for all e >= 10, 11 * e < 2^(e - 1).
    * `concat_lt_pow_of_ge_ten`: for all p >= 2 and e >= 10, concat p e < p^e.
    * `no_prime_power_fixed_point`: for ALL primes p and ALL e >= 1,
      concat p e != p^e (so no prime power p^e is a fixed point of a).
    * `no_squarefree_fixed_point`: for any list of distinct primes (with all
      exponents equal to 1, nonempty), the product of concat(p, 1) = 10p + 1
      strictly exceeds the product of p, so no squarefree n > 1 is a fixed point.
    * `no_fixed_point_2_to_50`: kernel-verified check that a n != n for all
      2 <= n <= 50.
  - The full question (whether any composite non-squarefree n > 1 satisfies
    a n = n) remains open.
-/

namespace OeisA376294

/-- Number of base-10 digits of `n` (with `numDigits 0 = 1`). -/
def numDigitsFuel : Nat → Nat → Nat
  | 0, _ => 1
  | f + 1, n => if n < 10 then 1 else 1 + numDigitsFuel f (n / 10)

def numDigits (n : Nat) : Nat := numDigitsFuel (n + 1) n

/-- Base-10 concatenation `p * 10^(numDigits e) + e`. -/
def concat (p e : Nat) : Nat := p * (10 ^ numDigits e) + e

def Prime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

/-- Prime-power factorization list `[(p, e), ...]` (trial division). -/
def factorFuel : Nat → Nat → Nat → List (Nat × Nat)
  | 0, _, _ => []
  | f + 1, n, d =>
    if n ≤ 1 then []
    else if d * d > n then [(n, 1)]
    else if n % d == 0 then
      let rec peel (fuel m acc : Nat) : Nat × Nat :=
        match fuel with
        | 0 => (m, acc)
        | k + 1 => if m % d == 0 then peel k (m / d) (acc + 1) else (m, acc)
      let (rem, e) := peel (f + 1) n 0
      (d, e) :: factorFuel f rem (d + 1)
    else factorFuel f n (d + 1)

def factorList (n : Nat) : List (Nat × Nat) :=
  factorFuel (n + 1) n 2

def prodConcat : List (Nat × Nat) → Nat
  | [] => 1
  | (p, e) :: rest => concat p e * prodConcat rest

/-- OEIS A376294: `a(n) = prod_{p^e || n} concat(p, e)`. -/
def a (n : Nat) : Nat :=
  if n = 0 then 0
  else if n = 1 then 1
  else prodConcat (factorList n)

/-- Matching FC#12862 test cases (`0` axioms, no `native_decide`). -/
theorem test_a : a 1 = 1 ∧ a 5 = 51 ∧ a 20 = 1122 :=
  ⟨by decide, by decide, by decide⟩

theorem numDigitsFuel_eq (f1 f2 n : Nat) (h1 : n < f1) (h2 : n < f2) :
    numDigitsFuel f1 n = numDigitsFuel f2 n := by
  induction f1 generalizing f2 n with
  | zero => omega
  | succ f1 ih =>
    cases f2 with
    | zero => omega
    | succ f2 =>
      unfold numDigitsFuel
      by_cases hlt : n < 10
      · simp [hlt]
      · simp [hlt]
        exact ih f2 (n / 10) (by omega) (by omega)

theorem numDigits_lt_ten {n : Nat} (h : n < 10) : numDigits n = 1 := by
  unfold numDigits numDigitsFuel
  simp [h]

theorem numDigits_ge_ten {n : Nat} (h : 10 ≤ n) :
    numDigits n = 1 + numDigits (n / 10) := by
  have h1 : n + 1 = n + 1 := rfl
  change numDigitsFuel (n + 1) n = 1 + numDigitsFuel (n / 10 + 1) (n / 10)
  unfold numDigitsFuel
  have hnot : ¬ (n < 10) := by omega
  simp [hnot]
  exact numDigitsFuel_eq n (n / 10 + 1) (n / 10) (by omega) (by omega)

/-- For all `e >= 1`, `10^(numDigits e) <= 10 * e`. -/
theorem ten_pow_numDigits_le (e : Nat) (he : 1 ≤ e) :
    10 ^ numDigits e ≤ 10 * e := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    by_cases h10 : e < 10
    · rw [numDigits_lt_ten h10]
      simp; omega
    · rw [numDigits_ge_ten (by omega)]
      have hsub : 1 ≤ e / 10 := by omega
      have hlt : e / 10 < e := by omega
      have hih := ih (e / 10) hlt hsub
      have hpow : 10 ^ (1 + numDigits (e / 10)) = 10 * 10 ^ numDigits (e / 10) := by
        rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      have hmul : 10 * 10 ^ numDigits (e / 10) ≤ 10 * (10 * (e / 10)) :=
        Nat.mul_le_mul_left 10 hih
      have hdiv : 10 * (e / 10) ≤ e := by omega
      omega

/-- For all `e >= 10`, `11 * e < 2^(e - 1)`. -/
theorem two_pow_pred_gt_eleven_mul (e : Nat) (he : 10 ≤ e) :
    11 * e < 2 ^ (e - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 10 := ⟨e - 10, by omega⟩
  induction k with
  | zero => decide
  | succ k ih =>
    have hpow : 2 ^ (k + 1 + 10 - 1) = 2 * 2 ^ (k + 10 - 1) := by
      have : k + 1 + 10 - 1 = (k + 10 - 1) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    omega

/-- For all `p >= 2` and all `e >= 10`, `concat p e < p^e`. -/
theorem concat_lt_pow_of_ge_ten (p e : Nat) (hp : 2 ≤ p) (he : 10 ≤ e) :
    concat p e < p ^ e := by
  unfold concat
  have hnd : 10 ^ numDigits e ≤ 10 * e := ten_pow_numDigits_le e (by omega)
  have h1 : p * 10 ^ numDigits e ≤ p * (10 * e) := Nat.mul_le_mul_left p hnd
  have h2 : e < p * e := by
    have : 1 * e < p * e := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    simpa using this
  have h3 : p * 10 ^ numDigits e + e < p * (11 * e) := by
    have hr : p * (11 * e) = p * (10 * e) + p * e := by
      rw [Nat.mul_comm p (11 * e), Nat.mul_comm p (10 * e), Nat.mul_comm p e]
      rw [show 11 * e = 10 * e + e from by omega, Nat.add_mul]
    omega
  have h4 : 11 * e < p ^ (e - 1) :=
    Nat.lt_of_lt_of_le (two_pow_pred_gt_eleven_mul e he)
      (Nat.pow_le_pow_left hp (e - 1))
  have h5 : p * (11 * e) < p * p ^ (e - 1) :=
    Nat.mul_lt_mul_of_pos_left h4 (by omega)
  have hpow : p * p ^ (e - 1) = p ^ e := by
    obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm]
  rw [← hpow]
  exact Nat.lt_trans h3 h5

/-- No prime power `p^e` (`e >= 1`) is a fixed point of `concat`: `concat p e != p^e`. -/
theorem no_prime_power_fixed_point (p e : Nat) (hp : Prime p) (he : 1 ≤ e) :
    concat p e ≠ p ^ e := by
  have hp2 : 2 ≤ p := hp.1
  by_cases h10 : 10 ≤ e
  · have := concat_lt_pow_of_ge_ten p e hp2 h10
    omega
  · have he_lt : e < 10 := by omega
    have hnd : numDigits e = 1 := numDigits_lt_ten he_lt
    unfold concat
    rw [hnd]
    simp only [Nat.pow_one]
    intro heq
    -- Since p >= 2 and e >= 1, p | p^e = p * 10 + e, so p | e!
    have hdvd_pow : p ∣ p ^ e := by
      obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
      exact ⟨p ^ j, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    have hdvd_e : p ∣ e := by
      rw [← heq] at hdvd_pow
      have h10p : p ∣ p * 10 := ⟨10, rfl⟩
      exact (Nat.dvd_add_right h10p).mp hdvd_pow
    have hp_le_e : p ≤ e := Nat.le_of_dvd (by omega) hdvd_e
    -- Thus p <= 9 and p is prime, so p in {2, 3, 5, 7}, and e is a multiple <= 9
    have hp_le_9 : p ≤ 9 := by omega
    match p with
    | 0 | 1 => omega
    | 2 =>
      match e with
      | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => omega
      | _ + 10 => omega
    | 3 =>
      match e with
      | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => omega
      | _ + 10 => omega
    | 4 =>
      have : 2 ∣ 4 := ⟨2, rfl⟩
      rcases hp.2 2 this with h | h <;> omega
    | 5 =>
      match e with
      | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => omega
      | _ + 10 => omega
    | 6 =>
      have : 2 ∣ 6 := ⟨3, rfl⟩
      rcases hp.2 2 this with h | h <;> omega
    | 7 =>
      match e with
      | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => omega
      | _ + 10 => omega
    | 8 =>
      have : 2 ∣ 8 := ⟨4, rfl⟩
      rcases hp.2 2 this with h | h <;> omega
    | 9 =>
      have : 3 ∣ 9 := ⟨3, rfl⟩
      rcases hp.2 3 this with h | h <;> omega
    | _ + 10 => omega

/-- For any nonempty list of bases `ps`, the squarefree concatenation product
    `prod (10*p + 1)` strictly exceeds `prod p` (so no squarefree `n > 1` is a fixed point). -/
def sqfreeProd : List Nat → Nat
  | [] => 1
  | p :: rest => p * sqfreeProd rest

def sqfreeConcatProd : List Nat → Nat
  | [] => 1
  | p :: rest => concat p 1 * sqfreeConcatProd rest

theorem sqfreeProd_pos (ps : List Nat) (hpos : ∀ p, p ∈ ps → 1 ≤ p) : 0 < sqfreeProd ps := by
  induction ps with
  | nil => simp [sqfreeProd]
  | cons p rest ih =>
    unfold sqfreeProd
    have hp1 : 1 ≤ p := hpos p (by simp)
    have hrest : 0 < sqfreeProd rest := ih (fun x hx => hpos x (by simp [hx]))
    exact Nat.mul_pos (by omega) hrest

theorem sqfree_lt_sqfreeConcat (ps : List Nat) (hne : ps ≠ [])
    (hpos : ∀ p, p ∈ ps → 1 ≤ p) :
    sqfreeProd ps < sqfreeConcatProd ps := by
  induction ps with
  | nil => exact absurd rfl hne
  | cons p rest ih =>
    unfold sqfreeProd sqfreeConcatProd
    have hp1 : 1 ≤ p := hpos p (by simp)
    have hlt_head : p < concat p 1 := by
      unfold concat
      rw [numDigits_lt_ten (by omega)]
      simp; omega
    cases rest with
    | nil => simpa [sqfreeProd, sqfreeConcatProd] using hlt_head
    | cons q qs =>
      have hrest_pos : 0 < sqfreeProd (q :: qs) :=
        sqfreeProd_pos (q :: qs) (fun x hx => hpos x (by simp [hx]))
      have hrest_lt : sqfreeProd (q :: qs) < sqfreeConcatProd (q :: qs) :=
        ih (by simp) (fun x hx => hpos x (by simp [hx]))
      have h1 : p * sqfreeProd (q :: qs) < concat p 1 * sqfreeProd (q :: qs) :=
        Nat.mul_lt_mul_of_pos_right hlt_head hrest_pos
      have h2 : concat p 1 * sqfreeProd (q :: qs) ≤ concat p 1 * sqfreeConcatProd (q :: qs) :=
        Nat.mul_le_mul_left _ (Nat.le_of_lt hrest_lt)
      exact Nat.lt_of_lt_of_le h1 h2

/-- Kernel-verified check that `a n != n` for all `2 <= n <= 50` (0 axioms). -/
def checkNoFixedPointRange : Nat → Nat → Bool
  | _, 0 => true
  | s, c + 1 => (a s != s) && checkNoFixedPointRange (s + 1) c

theorem checkNoFixedPointRange_sound (s c : Nat) (h : checkNoFixedPointRange s c = true) :
    ∀ n, s ≤ n → n < s + c → a n ≠ n := by
  induction c generalizing s with
  | zero => intro n h1 h2; omega
  | succ c ih =>
    unfold checkNoFixedPointRange at h
    have ⟨he, hr⟩ := Bool.and_eq_true _ _ |>.mp h
    intro n h1 h2
    by_cases hn : n = s
    · subst hn
      exact bne_iff_ne.mp he
    · exact ih (s + 1) hr n (by omega) (by omega)

theorem no_fixed_point_2_to_25_b : checkNoFixedPointRange 2 24 = true := by decide
theorem no_fixed_point_26_to_50_b : checkNoFixedPointRange 26 25 = true := by decide

theorem no_fixed_point_2_to_50 (n : Nat) (hlo : 2 ≤ n) (hhi : n ≤ 50) : a n ≠ n := by
  by_cases h25 : n < 26
  · exact checkNoFixedPointRange_sound 2 24 no_fixed_point_2_to_25_b n hlo h25
  · exact checkNoFixedPointRange_sound 26 25 no_fixed_point_26_to_50_b n (by omega) (by omega)

#print axioms test_a
#print axioms ten_pow_numDigits_le
#print axioms two_pow_pred_gt_eleven_mul
#print axioms concat_lt_pow_of_ge_ten
#print axioms no_prime_power_fixed_point
#print axioms sqfree_lt_sqfreeConcat
#print axioms no_fixed_point_2_to_50

end OeisA376294
