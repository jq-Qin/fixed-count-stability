module

public import FixedCounts.Classical

@[expose] public section

/-! A verified duplicate-free enumerator, used only for the small exceptions. -/
namespace FixedCounts.Classical

def bags : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | n + 1, w => w.dedup.flatMap fun a => (bags n (w.erase a)).map (a :: ·)

theorem bags_nodup (n : ℕ) (w : List ℕ) : (bags n w).Nodup := by
  induction n generalizing w with
  | zero => simp [bags]
  | succ n ih =>
    rw [bags, List.nodup_flatMap]
    constructor
    · intro a _
      exact (ih _).map (fun _ _ h => (List.cons.inj h).2)
    · apply (List.nodup_dedup w).pairwise_of_forall_ne
      intro a _ b _ hne v ha hb
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨_, _, he⟩ := List.mem_map.mp hb
      exact hne (List.cons.inj he).1.symm

theorem mem_bags {n : ℕ} {w v : List ℕ} (len : w.length = n) :
    v ∈ bags n w ↔ v.Perm w := by
  induction n generalizing w v with
  | zero =>
    have : w = [] := by simpa using len
    subst w
    simp [bags]
  | succ n ih =>
    rw [bags, List.mem_flatMap]
    constructor
    · rintro ⟨a,ha,hv⟩
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      have hm := List.mem_dedup.mp ha
      have hh : (w.erase a).length = n := by
        rw [List.length_erase_of_mem hm, len]
        rfl
      exact (((ih hh).mp hu).cons a).trans (List.perm_cons_erase hm).symm
    · intro hv
      cases v with
      | nil => simp [← hv.length_eq] at len
      | cons a u =>
        have hm := hv.mem_iff.mp (show a ∈ a :: u by simp)
        have hh : (w.erase a).length = n := by
          rw [List.length_erase_of_mem hm, len]
          rfl
        refine ⟨a, List.mem_dedup.mpr hm, List.mem_map.mpr ⟨u, (ih hh).mpr ?_, rfl⟩⟩
        exact (hv.trans (List.perm_cons_erase hm)).cons_inv

def tally (p w : List ℕ) (s : ℕ) :=
  ((bags w.length w).filter fun u => occ p u == s).length

theorem ways_tally (p w : List ℕ) (s : ℕ) : ways p w s = tally p w s := by
  have eq : good p w s =
      ((bags w.length w).filter fun u => occ p u == s).toFinset := by
    ext u
    simp [mem_bags (n := w.length) (w := w) rfl]
  unfold ways tally
  rw [eq, List.toFinset_card_of_nodup ((bags_nodup _ _).filter _)]

def bag (a b : ℕ) : List ℕ := List.replicate a 0 ++ List.replicate b 1 ++ [2]

def flip : Equiv.Perm ℕ := Equiv.swap 1 2

theorem base_of_ne {s a b : ℕ}
    (h : ways [0,1,2] (bag a b) s ≠ ways [0,1,2] ((bag a b).map flip) s) :
    ¬ Invariant [0,1,2] s := by
  intro H
  apply h
  apply H
  · intro i hi
    simp [bag, List.mem_replicate] at hi
    grind
  · intro i hi
    simp at hi
    exact Equiv.swap_apply_of_ne_of_ne hi.2.1 hi.2.2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem exceptions {s : ℕ} (hs : s = 1 ∨ s = 2 ∨ s = 4 ∨ s = 6 ∨ s = 12) :
    ¬ Invariant [0,1,2] s := by
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · apply base_of_ne (a := 2) (b := 2)
    rw [ways_tally, ways_tally]
    decide +kernel
  · apply base_of_ne (a := 2) (b := 2)
    rw [ways_tally, ways_tally]
    decide +kernel
  · apply base_of_ne (a := 4) (b := 2)
    rw [ways_tally, ways_tally]
    decide +kernel
  · apply base_of_ne (a := 3) (b := 3)
    rw [ways_tally, ways_tally]
    decide +kernel
  · apply base_of_ne (a := 4) (b := 4)
    rw [ways_tally, ways_tally]
    decide +kernel

end FixedCounts.Classical
