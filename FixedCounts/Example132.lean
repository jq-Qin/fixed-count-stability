module

public import FixedCounts.Enumeration

@[expose] public section

/-! A direct kernel check on consecutive occurrences, independent of the
generating-function argument. The two bags differ by swapping letters 2 and 4. -/
namespace FixedCounts.Example132

open FixedCounts.Classical

def hits : List ℕ → ℕ
  | a :: b :: c :: xs =>
      (if a < c ∧ c < b then 1 else 0) + hits (b :: c :: xs)
  | _ => 0

def count (w : List ℕ) : ℕ :=
  (w.permutations.toFinset.filter fun v => hits v = 3).card

theorem count_fast (w : List ℕ) :
    count w = ((bags w.length w).filter fun v => hits v == 3).length := by
  have eq : (w.permutations.toFinset.filter fun v => hits v = 3) =
      ((bags w.length w).filter fun v => hits v == 3).toFinset := by
    ext v
    simp [List.mem_permutations, mem_bags (n := w.length) (w := w) rfl]
  unfold count
  rw [eq, List.toFinset_card_of_nodup ((bags_nodup _ _).filter _)]

def first := [1,2,2,3,3,4,4,4]
def second := [1,2,2,2,3,3,4,4]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem example_132 : (first.map (Equiv.swap 2 4)).Perm second ∧
    count first = 2 ∧ count second = 0 := by
  constructor
  · decide +kernel
  · rw [count_fast, count_fast]
    decide +kernel

end FixedCounts.Example132
