import OMAReductions.R_Erdos323_erdos_323_parts_ii_R1_H2_R1

/-! Proof of step Erdos323.erdos_323.parts.ii.R1.H2.R1.H1. -/

open Filter

theorem OMA.solution : OMA.R_Erdos323_erdos_323_parts_ii_R1_H2_R1.H1 := by
  intro h k m hm hmk
  obtain ⟨C, X, hC, hX⟩ := h k m hm hmk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  refine Asymptotics.IsBigO.of_bound ((C : ℝ) ^ ((k : ℝ)⁻¹)) ?_
  filter_upwards [Filter.eventually_ge_atTop X] with x hx
  have hcast : (x : ℝ) ^ m ≤ (C : ℝ) * (Erdos323.f k m x : ℝ) ^ k := by
    exact_mod_cast hX x hx
  have hrpow := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (x : ℝ) ^ m) hcast (inv_nonneg.mpr hk_pos.le)
  have hlhs : ((x : ℝ) ^ m) ^ ((k : ℝ)⁻¹) = (x : ℝ) ^ ((m : ℝ) / (k : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg x), div_eq_mul_inv]
  have hrhs : ((C : ℝ) * (Erdos323.f k m x : ℝ) ^ k) ^ ((k : ℝ)⁻¹) =
      (C : ℝ) ^ ((k : ℝ)⁻¹) * (Erdos323.f k m x : ℝ) := by
    rw [Real.mul_rpow (Nat.cast_nonneg C) (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      mul_inv_cancel₀ hk_pos.ne', Real.rpow_one]
  rw [hlhs, hrhs] at hrpow
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg x) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hrpow
