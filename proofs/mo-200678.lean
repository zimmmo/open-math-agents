import OMAStatements.S_mo_200678

-- Problem: mo-200678
-- Credit: @zimmmo
-- A finite count over the 2, 16 and 512 matrices with entries 0 or 1.

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_200678.main := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
