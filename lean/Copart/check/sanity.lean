import Copart
open Copart

-- val = id, k = 1, c = 0: the word [0, 1] is valid and [0, 2)-rooted
example : [0, 1] ∈ O (fun x => (x : ℤ)) 1 0 2 := by
  simp [mem_O, Valid, LastGE]
-- [0, 2] has an ascent of 2 > k = 1
example : [0, 2] ∉ O (fun x => (x : ℤ)) 1 0 3 := by
  simp [mem_O, Valid, LastGE]
-- last letter must be ≥ a
example : [1, 0] ∉ O (fun x => (x : ℤ)) 1 1 2 := by
  simp [mem_O, Valid, LastGE]
example : [1, 0] ∈ O (fun x => (x : ℤ)) 1 0 2 := by
  simp [mem_O, Valid, LastGE]
-- signed count of letters with val ≤ c
example : w (fun x => (x : ℤ)) 0 [0, 1] = 1 := by simp [w]
example : w (fun x => (x : ℤ)) 0 [1, 0] = -1 := by simp [w]
example : w (fun x => (x : ℤ)) 5 [1, 0, 2] = 1 := by simp [w]
