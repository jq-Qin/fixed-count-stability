module

public import FixedCounts.Enumeration

@[expose] public section
namespace FixedCounts.Classical

theorem square_interval (s : ℕ) :
    ∃ r : ℕ, r * r ≤ s ∧ s < (r+1)*(r+1) := by
  induction s with
  | zero => exact ⟨0, by decide⟩
  | succ s ih =>
    obtain ⟨r, h, k⟩ := ih
    by_cases h' : s+1 < (r+1)*(r+1)
    · exact ⟨r, by omega, h'⟩
    · exact ⟨r+1, by omega, by nlinarith⟩

/-- The upper rectangle has room for a positive inversion deficit smaller
than either side. Exactly five positive counts need separate treatment. -/
theorem near_product (s : ℕ) (hs : 0 < s)
    (he : ¬ (s = 1 ∨ s = 2 ∨ s = 4 ∨ s = 6 ∨ s = 12)) :
    ∃ a b d : ℕ, 0 < d ∧ d < a ∧ d < b ∧ s + d = a*b := by
  obtain ⟨r,lo,hi⟩ := square_interval s
  by_cases sq : s = r*r
  · have hr : 3 ≤ r := by
      by_contra! h
      have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases this with rfl|rfl|rfl <;> norm_num at sq <;> omega
    refine ⟨r-1, r+2, r-2, by omega, by omega, by omega, ?_⟩
    have h1 : r-1+1 = r := by omega
    have h2 : r-2+2 = r := by omega
    nlinarith [congrArg (· * (r+2)) h1]
  by_cases pr : s = r*(r+1)
  · have hr : 4 ≤ r := by
      by_contra! h
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> norm_num at pr <;> omega
    refine ⟨r-1, r+3, r-3, by omega, by omega, by omega, ?_⟩
    have h1 : r-1+1 = r := by omega
    have h2 : r-3+3 = r := by omega
    nlinarith [congrArg (· * (r+3)) h1]
  by_cases mid : s < r*(r+1)
  · have : r*(r+1) = r*r + r := by ring
    exact ⟨r, r+1, r*(r+1)-s, by omega, by omega, by omega, by omega⟩
  · have : (r+1)*(r+1) = r*(r+1) + (r+1) := by ring
    exact ⟨r+1,r+1,(r+1)*(r+1)-s, by omega, by omega, by omega, by omega⟩

theorem no_factor {i j a b s d : ℕ} (hi : i ≤ a) (hj : j ≤ b)
    (hd : 0 < d) (ha : d < a) (hb : d < b) (hs : s+d = a*b) : i*j ≠ s := by
  intro heq
  by_cases he : i < a
  · have h := Nat.mul_le_mul (Nat.succ_le_of_lt he) (le_refl b)
    rw [Nat.succ_mul] at h
    have h' := Nat.mul_le_mul_left i hj
    omega
  by_cases he' : j < b
  · have h := Nat.mul_le_mul (le_refl a) (Nat.succ_le_of_lt he')
    rw [Nat.mul_succ] at h
    have h' := Nat.mul_le_mul_right j hi
    omega
  have hu : i = a := by omega
  have hv : j = b := by omega
  rw [hu,hv] at heq
  omega

theorem one_letter (x : ℕ) (w : List ℕ) : occ [x] w = w.count x := by
  induction w with
  | nil => simp [occ]
  | cons a t ih => rw [occ, ih, List.count_cons]; simp [occ]

theorem occ_missing (x : ℕ) {w : List ℕ} (h : 1 ∉ w) : occ (x :: [1,2]) w = 0 := by
  induction w with
  | nil => simp [occ]
  | cons a t ih =>
    have ht : 1 ∉ t := fun hm => h (by simp [hm])
    rw [occ, ih ht, occ_absent ht]
    simp

theorem cut_at_one (l r : List ℕ) (hl : 1 ∉ l) (hr : 1 ∉ r) :
    occ [0,1,2] (l ++ 1 :: r) = l.count 0 * r.count 2 ∧
    occ [1,2] (l ++ 1 :: r) = r.count 2 := by
  induction l with
  | nil =>
    simp only [List.nil_append, List.count_nil, zero_mul]
    constructor
    · rw [occ, occ_missing 0 hr, ite_eq_right (by decide), add_zero]
    · rw [occ, occ_absent hr, ite_eq_left rfl, one_letter, zero_add]
  | cons a l ih =>
    simp only [List.mem_cons, not_or] at hl
    obtain ⟨h1,h2⟩ := ih hl.2
    rw [List.cons_append]
    constructor
    · rw [occ, h1, h2, List.count_cons, Nat.add_mul]
      by_cases he : a = 0 <;> simp [he]
    · rw [occ, h2, ite_eq_right (Ne.symm hl.1), add_zero]

theorem separated {a b d s : ℕ} (hd : 0 < d) (ha : d < a)
    (hb : d < b) (hs : s+d = a*b) :
    ways [0,1,2] ((bag a b).map flip) s = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨hp, ho⟩ := mem_good.mp hw
  have hc0 : w.count 0 = a := by
    rw [hp.count_eq 0]
    simp [bag, flip, List.count_append, List.count_replicate, Equiv.swap_apply_of_ne_of_ne]
  have hc1 : w.count 1 = 1 := by
    rw [hp.count_eq 1]
    simp [bag, flip, List.count_append, List.count_replicate, Equiv.swap_apply_of_ne_of_ne]
  have hc2 : w.count 2 = b := by
    rw [hp.count_eq 2]
    simp [bag, flip, List.count_append, List.count_replicate, Equiv.swap_apply_of_ne_of_ne]
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp (List.count_pos_iff.mp (show 0 < w.count 1 by omega))
  simp only [List.count_append, List.count_cons_self] at hc1
  have hl := List.count_eq_zero.mp (show l.count 1 = 0 by omega)
  have hr := List.count_eq_zero.mp (show r.count 1 = 0 by omega)
  rw [(cut_at_one l r hl hr).1] at ho
  rw [List.count_append] at hc0 hc2
  rw [List.count_cons_of_ne (by decide : (1:ℕ) ≠ 2)] at hc2
  exact no_factor (i:=l.count 0) (j:=r.count 2) (by omega) (by omega) hd ha hb hs ho

theorem zeros_front (n : ℕ) (w : List ℕ) :
    occ [0,1,2] (List.replicate n 0 ++ w) = occ [0,1,2] w + n * occ [1,2] w ∧
    occ [1,2] (List.replicate n 0 ++ w) = occ [1,2] w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    constructor
    · rw [occ, ih.1, ite_eq_left rfl, ih.2, Nat.succ_mul, Nat.add_assoc]
    · rw [occ, ih.2, ite_eq_right (by decide), add_zero]

theorem ones_block (n : ℕ) :
    occ [0,1,2] (List.replicate n 1 ++ [2]) = 0 ∧
    occ [1,2] (List.replicate n 1 ++ [2]) = n := by
  induction n with
  | zero => simp [occ]
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    constructor
    · rw [occ, ih.1, ite_eq_right (by decide), add_zero]
    · rw [occ, ih.2, ite_eq_left rfl, one_letter]
      simp [List.count_replicate]

/-- The word 0^i 1 0^d 1^j 2 has deficit d. -/
theorem adjacent_word (i d j : ℕ) :
    let w := List.replicate i 0 ++ 1 :: (List.replicate d 0 ++ (List.replicate j 1 ++ [2]))
    w.Perm (bag (i+d) (j+1)) ∧ occ [0,1,2] w + d = (i+d)*(j+1) := by
  dsimp only
  constructor
  · rw [List.perm_iff_count]
    intro u
    simp only [bag, List.replicate_add, List.count_append, List.count_cons]
    simp [List.count_replicate, List.count_cons]
    omega
  · rw [(zeros_front i _).1, occ, ite_eq_right (by decide), add_zero,
        (zeros_front d _).1, (ones_block j).1, (ones_block j).2, occ,
        (zeros_front d _).2, (ones_block j).2, ite_eq_left rfl, one_letter]
    simp [List.count_replicate]
    ring

theorem triple (s : ℕ) (hs : 0 < s) : ¬ Invariant [0,1,2] s := by
  by_cases he : s = 1 ∨ s = 2 ∨ s = 4 ∨ s = 6 ∨ s = 12
  · exact exceptions he
  obtain ⟨a,b,d,hd,ha,hb,eq⟩ := near_product s hs he
  apply base_of_ne (a := a) (b := b)
  rw [separated hd ha hb eq]
  apply Nat.ne_of_gt
  apply Finset.card_pos.mpr
  have h := adjacent_word (a-d) d (b-1)
  dsimp only at h
  rw [Nat.sub_add_cancel ha.le, Nat.sub_add_cancel (by omega : 1 ≤ b)] at h
  exact ⟨_, mem_good.mpr ⟨h.1, Nat.add_right_cancel (h.2.trans eq.symm)⟩⟩

/-- Every distinct-letter pattern of length ≥ 3 fails fixed positive-count
symmetry, already over the alphabet consisting of its own letters. -/
theorem classical_instability (p : List ℕ) (hp : p.Nodup) (hm : 3 ≤ p.length)
    (s : ℕ) (hs : 0 < s) :
    ∃ w : List ℕ, w ⊆ p ∧ ∃ e : Equiv.Perm ℕ,
    (∀ i, i ∉ p → e i = i) ∧ ways p w s ≠ ways p (w.map e) s := by
  have H := from_triple (triple s hs) p hp hm
  unfold Invariant at H
  push Not at H
  exact H

end FixedCounts.Classical
