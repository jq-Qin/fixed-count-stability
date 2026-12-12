module

public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
Classical patterns on the pattern alphabet. A word that uses only the
letters of a permutation pattern can realize it only by literal matching.
The bag is an unordered list, and distinct arrangements count only once.
-/
namespace FixedCounts.Classical
open Finset

def occ : List ℕ → List ℕ → ℕ
  | [], _ => 1
  | _ :: _, [] => 0
  | p :: ps, x :: xs =>
      occ (p :: ps) xs + if x = p then occ ps xs else 0
termination_by _ w => w.length

def good (p w : List ℕ) (s : ℕ) : Finset (List ℕ) :=
  w.permutations.toFinset.filter fun u => occ p u = s

def ways (p w : List ℕ) (s : ℕ) : ℕ := (good p w s).card

@[simp] theorem mem_good {p w u : List ℕ} {s : ℕ} :
    u ∈ good p w s ↔ u.Perm w ∧ occ p u = s := by
  simp [good, List.mem_permutations]

theorem occ_absent {x : ℕ} {p w : List ℕ} (h : x ∉ w) :
    occ (x :: p) w = 0 := by
  induction w with
  | nil => simp [occ]
  | cons a t ih =>
    simp only [List.mem_cons, not_or] at h
    rw [occ, ite_eq_right (Ne.symm h.1), ih h.2, Nat.add_zero]

theorem header (p w : List ℕ) (s x : ℕ) (hx : x ∉ w) :
    ways (x :: p) (x :: w) s = ways p w s +
      ∑ a ∈ w.toFinset, ways (x :: p) (x :: w.erase a) s := by
  let f : ℕ → Finset (List ℕ) := fun a =>
    if a = x then good p w s else good (x :: p) (x :: w.erase a) s
  let B : ℕ → Finset (List ℕ) := fun a => (f a).image (List.cons a)
  have parts : good (x :: p) (x :: w) s = (insert x w.toFinset).biUnion B := by
    ext u
    simp only [mem_good, mem_biUnion, mem_insert, List.mem_toFinset, B, mem_image]
    cases u with
    | nil => simp
    | cons a v =>
      constructor
      · rintro ⟨hp, ho⟩
        have ha := hp.mem_iff.mp (show a ∈ a :: v by simp)
        rw [List.mem_cons] at ha
        refine ⟨a, ha, v, ?_, rfl⟩
        by_cases eq : a = x
        · subst a
          have hv := (List.perm_cons x).mp hp
          simpa [f, hv, occ, occ_absent (show x ∉ v from fun h => hx (hv.mem_iff.mp h))] using ho
        · have hw := ha.resolve_left eq
          have perm : (a :: v).Perm (a :: x :: w.erase a) :=
            (hp.trans ((List.perm_cons_erase hw).cons x)).trans (List.Perm.swap a x _)
          have hv := (List.perm_cons a).mp perm
          simpa [f, eq, hv, occ] using ho
      · rintro ⟨b, hb, z, hz, he⟩
        obtain ⟨rfl, rfl⟩ := List.cons.inj he
        by_cases eq : b = x
        · subst b
          simp only [f, ite_true, mem_good] at hz
          refine ⟨hz.1.cons x, ?_⟩
          have hnot : x ∉ z := fun h => hx (hz.1.mem_iff.mp h)
          rw [occ, occ_absent hnot, ite_eq_left rfl, zero_add, hz.2]
        · have hw := hb.resolve_left eq
          simp only [f, ite_eq_right eq, mem_good] at hz
          refine ⟨(hz.1.cons b).trans ((List.Perm.swap x b _).trans
            ((List.perm_cons_erase hw).symm.cons x)), ?_⟩
          rw [occ, ite_eq_right eq, add_zero, hz.2]
  have dis : (↑(insert x w.toFinset : Finset ℕ) : Set ℕ).PairwiseDisjoint B := by
    intro a _ b _ hne
    apply Finset.disjoint_left.mpr
    intro z h1 h2
    obtain ⟨u, _, rfl⟩ := mem_image.mp h1
    obtain ⟨v, _, he⟩ := mem_image.mp h2
    exact hne (List.cons.inj he).1.symm
  unfold ways
  rw [parts, card_biUnion dis, sum_insert (by simpa using hx)]
  have bc (a : ℕ) : (B a).card = (f a).card :=
    card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)
  simp only [bc]
  congr 1
  · simp [f]
  · refine sum_congr rfl ?_
    intro a ha
    have ne : a ≠ x := fun he => hx (he ▸ (List.mem_toFinset.mp ha : a ∈ w))
    simp [f, ne]

/-- Invariance restricted to words using only letters of the given pattern.
Failure is already a witness against unrestricted classical s-stability. -/
def Invariant (p : List ℕ) (s : ℕ) : Prop :=
  ∀ w : List ℕ, w ⊆ p → ∀ e : Equiv.Perm ℕ,
    (∀ i, i ∉ p → e i = i) → ways p w s = ways p (w.map e) s

theorem invariant_tail {x s : ℕ} {p : List ℕ}
    (hx : x ∉ p) (H : Invariant (x :: p) s) : Invariant p s := by
  intro w hw e he
  have ex := he x hx
  have em : ∀ i, i ∉ x :: p → e i = i := fun i h => he i (fun hi => h (by simp [hi]))
  have step (u : List ℕ) (hu : u ⊆ p) :
      ways (x :: p) (x :: u) s = ways (x :: p) (x :: u.map e) s := by
    have hh := H (x :: u) (List.cons_subset_cons x hu) e em
    simpa only [List.map_cons, ex] using hh
  have nx : x ∉ w := fun t => hx (hw t)
  have nx' : x ∉ w.map e := by
    rw [← ex, List.mem_map_of_injective e.injective]
    exact nx
  have eq := step w hw
  rw [header p w s x nx, header p (w.map e) s x nx'] at eq
  have sums : (∑ a ∈ w.toFinset, ways (x::p) (x :: w.erase a) s) =
      ∑ b ∈ (w.map e).toFinset, ways (x::p) (x :: (w.map e).erase b) s := by
    refine sum_bij (fun a _ => e a) ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
    · intro a ha
      simpa using List.mem_map_of_mem (f := e) (List.mem_toFinset.mp ha)
    · intro b hb
      simpa using List.mem_map.mp (List.mem_toFinset.mp hb)
    · intro a _
      rw [← List.map_erase e.injective]
      exact step _ (fun _ hh => hw (List.erase_subset hh))
  rw [sums] at eq
  exact Nat.add_right_cancel eq

theorem occ_map (e : Equiv.Perm ℕ) (p w : List ℕ) :
    occ (p.map e) (w.map e) = occ p w := by
  induction w generalizing p with
  | nil => cases p <;> simp [occ]
  | cons a w ih =>
    cases p with
    | nil => simp [occ]
    | cons b p =>
      simp only [List.map_cons, occ, e.injective.eq_iff]
      rw [← List.map_cons, ih, ih]

theorem ways_map (e : Equiv.Perm ℕ) (p w : List ℕ) (s : ℕ) :
    ways (p.map e) (w.map e) s = ways p w s := by
  have same : good (p.map e) (w.map e) s = (good p w s).image (List.map e) := by
    ext z
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := mem_good.mp h
      refine mem_image.mpr ⟨z.map e.symm, mem_good.mpr ⟨?_, ?_⟩, ?_⟩
      · simpa using h1.map e.symm
      · simpa using (occ_map e.symm (p.map e) z).trans h2
      · simp
    · intro h
      obtain ⟨u, hu, rfl⟩ := mem_image.mp h
      obtain ⟨hp, hc⟩ := mem_good.mp hu
      exact mem_good.mpr ⟨hp.map e, (occ_map e p u).trans hc⟩
  unfold ways
  rw [same, card_image_of_injective _ (List.map_injective_iff.mpr e.injective)]

theorem invariant_map {p : List ℕ} {s : ℕ} (e : Equiv.Perm ℕ)
    (h : Invariant p s) : Invariant (p.map e) s := by
  intro w hw g hg
  let d := (e.trans g).trans e.symm
  have hfix : ∀ i, i ∉ p → d i = i := by
    intro i hi
    have hne : e i ∉ p.map e := by simpa [List.mem_map_of_injective e.injective] using hi
    simp [d, hg _ hne]
  have hsub : w.map e.symm ⊆ p := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (hw hu)
    simpa using hv
  have eq := h _ hsub d hfix
  rw [← ways_map e p (w.map e.symm) s, ← ways_map e p ((w.map e.symm).map d) s] at eq
  simpa [d, List.map_map, Function.comp_def] using eq

theorem normalize_three (a b c : ℕ) (h : [a,b,c].Nodup) :
    ∃ e : Equiv.Perm ℕ, [a,b,c].map e = [0,1,2] := by
  simp at h
  let f := Equiv.swap a 0
  have fa : f a = 0 := Equiv.swap_apply_left _ _
  have fb : f b ≠ 0 := fun hb => h.1.1 (f.injective (fa.trans hb.symm))
  let g := f.trans (Equiv.swap (f b) 1)
  have ga : g a = 0 := by
    change Equiv.swap (f b) 1 (f a) = 0
    rw [fa, Equiv.swap_apply_of_ne_of_ne (Ne.symm fb) (by decide)]
  have gb : g b = 1 := Equiv.swap_apply_left _ _
  have gc : g c ≠ 0 := fun hc => h.1.2 (g.injective (ga.trans hc.symm))
  have gc' : g c ≠ 1 := fun hc => h.2 (g.injective (gb.trans hc.symm))
  refine ⟨g.trans (Equiv.swap (g c) 2), ?_⟩
  simp only [List.map_cons, List.map_nil, Equiv.trans_apply, ga, gb]
  rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm gc) (by decide : (0:ℕ) ≠ 2),
      Equiv.swap_apply_of_ne_of_ne (Ne.symm gc') (by decide : (1:ℕ) ≠ 2),
      Equiv.swap_apply_left]

theorem from_triple {s : ℕ} (h : ¬ Invariant [0,1,2] s)
    (p : List ℕ) (hp : p.Nodup) (hlen : 3 ≤ p.length) : ¬ Invariant p s := by
  induction p with
  | nil => simp at hlen
  | cons a p ih =>
    intro H
    by_cases hl : 3 ≤ p.length
    · exact ih hp.tail hl (invariant_tail (List.nodup_cons.mp hp).1 H)
    · cases p with
      | nil => simp at hlen
      | cons b p =>
        cases p with
        | nil => simp at hlen
        | cons c p =>
          cases p with
          | nil =>
            obtain ⟨e, he⟩ := normalize_three a b c hp
            exact h (he ▸ invariant_map e H)
          | cons d p => simp at hl

end FixedCounts.Classical
