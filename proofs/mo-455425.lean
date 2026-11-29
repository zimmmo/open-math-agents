import OMAStatements.S_mo_455425

-- Problem: mo-455425
-- Credit: @zimmmo
-- x + 1 is a bijection with inverse y - 1. The polynomial x^101 + x^3 + 17 is strictly
-- increasing (odd powers are), so it is injective; it is continuous and tends to infinity at
-- both ends, so it is surjective.

theorem OMA.solution : type_of% @OMA.S_mo_455425.main := by
  refine ⟨⟨fun a b h => by simpa using h, fun y => ⟨y - 1, by simp⟩⟩, ?_, ?_⟩
  · -- injective: strictly monotone
    have h101 : StrictMono (fun x : ℝ => x ^ 101) := Odd.strictMono_pow (by decide)
    have h3 : StrictMono (fun x : ℝ => x ^ 3) := Odd.strictMono_pow (by decide)
    have hmono : StrictMono (fun x : ℝ => x ^ 101 + x ^ 3 + 17) :=
      (h101.add h3).add_const 17
    exact hmono.injective
  · -- surjective: continuous with the right limits
    have hcont : Continuous (fun x : ℝ => x ^ 101 + x ^ 3 + 17) := by fun_prop
    refine hcont.surjective ?_ ?_
    · -- for x at least 1 the value is at least x
      refine Filter.tendsto_atTop_mono' Filter.atTop ?_ Filter.tendsto_id
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      have h1 : x ≤ x ^ 101 := le_self_pow₀ hx (by norm_num)
      have h2 : (0 : ℝ) ≤ x ^ 3 := by positivity
      show id x ≤ x ^ 101 + x ^ 3 + 17
      simp only [id]
      linarith
    · -- for x at most -1 the value is at most x + 17
      refine Filter.tendsto_atBot_mono' Filter.atBot ?_
        (Filter.tendsto_atBot_add_const_right Filter.atBot (17 : ℝ) Filter.tendsto_id)
      filter_upwards [Filter.eventually_le_atBot (-1 : ℝ)] with x hx
      have hsq : (1 : ℝ) ≤ x ^ 2 := by nlinarith
      have hp : (1 : ℝ) ≤ (x ^ 2) ^ 50 := one_le_pow₀ hsq
      have e101 : x ^ 101 = x * (x ^ 2) ^ 50 := by ring
      have e3 : x ^ 3 = x * x ^ 2 := by ring
      have h1 : x ^ 101 ≤ x := by
        rw [e101]
        nlinarith
      have h2 : x ^ 3 ≤ 0 := by
        rw [e3]
        nlinarith
      show x ^ 101 + x ^ 3 + 17 ≤ id x + 17
      simp only [id]
      linarith
