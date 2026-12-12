module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset
namespace FixedCounts.Clusters

/-- Starts 0 and L are marked. All cuts k | k+1 before the final
window must be crossed by a marked window. -/
def Connected (m L : ℕ) (J : Finset ℕ) : Prop :=
  ∀ k : ℕ, k < L → k+1 < m ∨ ∃ i ∈ J, i ≤ k ∧ k+1 < i+m

open scoped Classical in
noncomputable def contribution (m L : ℕ) (I : Finset ℕ) : ℤ :=
  ∑ J ∈ I.powerset, if Connected m L J then (-1 : ℤ)^(2 + J.card) else 0

theorem alternating (I : Finset ℕ) :
    ∑ J ∈ I.powerset, (-1 : ℤ)^(2 + J.card) = if I = ∅ then 1 else 0 := by
  have h := Finset.sum_pow_mul_eq_add_pow (-1 : ℤ) 1 I
  by_cases he : I = ∅
  · simp [he]
  · have hn := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr he)
    simpa [pow_add, he, zero_pow hn] using h

theorem short_sign {m L : ℕ} (h : L < m) (I : Finset ℕ) :
    contribution m L I = if I = ∅ then 1 else 0 := by
  have hc (J : Finset ℕ) : Connected m L J :=
    fun k hk => Or.inl (by omega)
  simp only [contribution, hc, ite_true]
  exact alternating I

theorem bridge_iff {m L h : ℕ} (hm : 0 < m) (lo : m ≤ L) (hi : L < m+h)
    {J : Finset ℕ} (spacing : ∀ i ∈ J, h ≤ i ∧ i+h ≤ L) :
    Connected m L J ↔ J.Nonempty := by
  constructor
  · intro hc
    obtain ⟨i,hi',_⟩ := (hc (m-1) (by omega)).resolve_left (by omega)
    exact ⟨i,hi'⟩
  · rintro ⟨i,hj⟩ k hk
    obtain ⟨_,_⟩ := spacing i hj
    by_cases hcut : k+1 < m
    · exact Or.inl hcut
    · exact Or.inr ⟨i, hj, by omega, by omega⟩

theorem bridge_sign {m L h : ℕ} (hm : 0 < m) (lo : m ≤ L) (hi : L < m+h)
    (I : Finset ℕ) (spacing : ∀ i ∈ I, h ≤ i ∧ i+h ≤ L) :
    contribution m L I = if I = ∅ then 0 else -1 := by
  classical
  have one : (∑ J ∈ I.powerset, if J = ∅ then (1:ℤ) else 0) = 1 := by simp
  have res : contribution m L I + 1 = if I = ∅ then 1 else 0 := by
    conv_lhs => rhs; rw [← one]
    rw [contribution, ← sum_add_distrib, ← alternating]
    refine sum_congr rfl ?_
    intro J hj
    have sub := Finset.mem_powerset.mp hj
    have hz := bridge_iff hm lo hi (J := J) (fun i h' => spacing i (sub h'))
    by_cases he : J = ∅
    · subst J; simp [hz]
    · simp [hz, Finset.nonempty_iff_ne_empty.mpr he, he]
  by_cases he : I = ∅ <;> simp only [he, ite_true, ite_false] at res ⊢ <;> omega

/-- The first step at which repeated extensions reach disjoint endpoints. -/
theorem extension_length {d m h : ℕ} (hd : d < m) (hh : 0 < h) :
    ∃ t : ℕ, 0 < t ∧ m ≤ d+t*h ∧ d+t*h < m+h := by
  have ex : ∃ t : ℕ, m ≤ d + t*h := by
    have aux := Nat.mul_le_mul_left m hh
    exact ⟨m, by omega⟩
  let t := Nat.find ex
  have ht : m ≤ d+t*h := Nat.find_spec ex
  have pt : 0 < t := by
    by_contra! ht'
    have : t = 0 := by omega
    rw [this,zero_mul] at ht
    omega
  have prev : ¬ m ≤ d+(t-1)*h := Nat.find_min ex (show t-1 < t by omega)
  have he : (t-1)*h + h = t*h := by rw [← Nat.succ_mul, show (t-1).succ = t by omega]
  exact ⟨t,pt,ht,by omega⟩

/-- Window start i contains position x. -/
def sees (m i x : ℕ) : Prop := i ≤ x ∧ x < i + m

/-- A minimal pair covering two tied positions at distance < m has
no intervening occurrence. The start set can be arbitrary. -/
theorem no_intermediate {m a b x y : ℕ} {P : ℕ → Prop}
    (hab : a < b) (hx : sees m a x) (hy : sees m b y)
    (hd : y < x+m)
    (first : P a) (last : P b)
    (minimal : ∀ i j, P i → P j → i < j → sees m i x → sees m j y → b-a ≤ j-i)
    (i : ℕ) (hai : a < i) (hib : i < b) : ¬ P i := by
  intro hpi
  by_cases hi : i ≤ x
  · have hz := minimal i b hpi last hib ⟨hi, by unfold sees at hx; omega⟩ hy
    omega
  · have hz := minimal a i first hpi hai hx ⟨by unfold sees at hy; omega, by omega⟩
    omega

end FixedCounts.Clusters
