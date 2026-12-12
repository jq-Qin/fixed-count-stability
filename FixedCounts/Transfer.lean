module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
A coefficientwise proof of the root-transfer step. R is the coefficient ring
before specializing the distinguished variable, A the ambient series ring
in which the reciprocal exists, and S the target integral domain.
-/
namespace FixedCounts.Transfer

open Finset
variable {R A S : Type*} [CommRing R] [CommRing A] [CommRing S] [IsDomain S]

/-- Coefficients of the identity D(t) F(t) = 1 in A. -/
structure Reciprocal (ι : R →+* A) (D : ℕ → R) (F : ℕ → A) : Prop where
  constant : ι (D 0) * F 0 = 1
  step (n : ℕ) : ι (D 0) * F (n+1) =
    -∑ i ∈ range (n+1), ι (D (i+1)) * F (n-i)

/-- Numerators after clearing powers of the constant coefficient. -/
def scaled (D : ℕ → R) : ℕ → R
  | 0 => 1
  | n+1 => -∑ i ∈ range (n+1), D (i+1) * scaled D (n-i) * D 0 ^ i
termination_by n => n
decreasing_by omega

theorem scaled_eq {ι : R →+* A} {D : ℕ → R} {F : ℕ → A}
    (h : Reciprocal ι D F) (n : ℕ) :
    ι (scaled D n) = ι (D 0) ^ (n+1) * F n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [scaled, h.constant]
    | succ n =>
      rw [scaled, map_neg, map_sum, pow_succ _ (n+1), mul_assoc, h.step,
        mul_neg, Finset.mul_sum]
      congr 1
      refine sum_congr rfl ?_
      intro i hi
      have hin : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [map_mul, map_mul, map_pow, ih (n-i) (by omega)]
      have pow : ι (D 0) ^ (n-i+1) * ι (D 0) ^ i = ι (D 0) ^ (n+1) := by
        rw [← pow_add, show n-i+1+i = n+1 by omega]
      calc
        _ = (ι (D 0) ^ (n-i+1) * ι (D 0) ^ i) * (ι (D (i+1)) * F (n-i)) := by ring
        _ = _ := by rw [pow]

omit [IsDomain S] in
theorem scaled_root (φ : R →+* S) {D : ℕ → R}
    (hz : φ (D 0) = 0) (s : ℕ) :
    φ (scaled D s) = (-φ (D 1)) ^ s := by
  induction s with
  | zero => simp [scaled]
  | succ n ih =>
    rw [scaled, map_neg, map_sum, sum_eq_single_of_mem 0 (by simp)]
    · rw [map_mul, map_mul, map_pow, pow_zero, mul_one, Nat.sub_zero, ih, pow_succ]
      ring
    · intro i _ hi
      rw [map_mul, map_pow, hz, zero_pow hi, mul_zero]

def weighted {B : Type*} [CommRing B] (w F : ℕ → B) (s : ℕ) : B :=
  ∑ j ∈ range (s+1), w j * F j

def numerator (D w : ℕ → R) (s : ℕ) : R :=
  ∑ j ∈ range (s+1), w j * scaled D j * D 0 ^ (s-j)

theorem numerator_eq {ι : R →+* A} {D : ℕ → R} {F : ℕ → A}
    (h : Reciprocal ι D F) (w : ℕ → R) (s : ℕ) :
    ι (numerator D w s) = ι (D 0) ^ (s+1) * weighted (ι ∘ w) F s := by
  unfold numerator weighted
  rw [map_sum, Finset.mul_sum]
  refine sum_congr rfl ?_
  intro j hj
  have hj' := mem_range.mp hj
  rw [map_mul, map_mul, map_pow, scaled_eq h, Function.comp_apply]
  calc
    _ = (ι (D 0) ^ (j+1) * ι (D 0) ^ (s-j)) * (ι (w j) * F j) := by ring
    _ = _ := by rw [← pow_add, show j+1+(s-j) = s+1 by omega]

omit [IsDomain S] in
theorem numerator_root (φ : R →+* S) {D : ℕ → R}
    (hz : φ (D 0) = 0) (w : ℕ → R) (s : ℕ) :
    φ (numerator D w s) = φ (w s) * (-φ (D 1)) ^ s := by
  unfold numerator
  rw [map_sum, sum_eq_single_of_mem s (by simp)]
  · rw [map_mul, map_mul, scaled_root φ hz, map_pow, Nat.sub_self, pow_zero, mul_one]
  · intro i hi hn
    have h := mem_range.mp hi
    rw [map_mul, map_pow, hz, zero_pow (by omega : s-i ≠ 0), mul_zero]

/-- One weighted equality forces a common root; no division in S is used. -/
theorem transfer {ι : R →+* A} (hi : Function.Injective ι) (φ : R →+* S)
    {D E w : ℕ → R} {F G : ℕ → A} {s : ℕ}
    (hF : Reciprocal ι D F) (hG : Reciprocal ι E G)
    (hz : φ (D 0) = 0) (hn : φ (D 1) ≠ 0) (hw : φ (w s) ≠ 0)
    (he : weighted (ι ∘ w) F s = weighted (ι ∘ w) G s) :
    φ (E 0) = 0 := by
  have cross : numerator D w s * E 0 ^ (s+1) = numerator E w s * D 0 ^ (s+1) := by
    apply hi
    rw [map_mul, map_mul, map_pow, map_pow, numerator_eq hF, numerator_eq hG, he]
    ring
  have q := congrArg φ cross
  rw [map_mul, map_mul, map_pow, map_pow, hz, zero_pow (Nat.succ_ne_zero _), mul_zero,
    numerator_root φ hz] at q
  by_contra hne
  exact (mul_ne_zero (mul_ne_zero hw (pow_ne_zero s (neg_ne_zero.mpr hn)))
    (pow_ne_zero (s+1) hne)) q

theorem one_count {ι : R →+* A} (hi : Function.Injective ι) (φ : R →+* S)
    {D E : ℕ → R} {F G : ℕ → A} {s : ℕ}
    (hF : Reciprocal ι D F) (hG : Reciprocal ι E G)
    (hz : φ (D 0) = 0) (hn : φ (D 1) ≠ 0) (he : F s = G s) :
    φ (E 0) = 0 := by
  let w : ℕ → R := fun j => if j = s then 1 else 0
  refine transfer (w := w) (s := s) hi φ hF hG hz hn (by simp [w]) ?_
  unfold weighted
  apply sum_congr rfl
  intro i _
  by_cases e : i = s
  · subst i; rw [he]
  · simp [w,e]

end FixedCounts.Transfer
