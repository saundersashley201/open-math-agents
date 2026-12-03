import OMAReductions.R_Erdos322_erdos_322_R1_H2_R1

/-! Proof of step Erdos322.erdos_322.R1.H2.R1.H1. -/

theorem OMA.solution : OMA.R_Erdos322_erdos_322_R1_H2_R1.H1 := by
  intro h k hk
  obtain ⟨m, hm, hN⟩ := h k hk
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  refine ⟨(m : ℝ)⁻¹, inv_pos.mpr hm_pos, Set.infinite_of_forall_exists_gt ?_⟩
  intro N
  obtain ⟨n, hNn, hn⟩ := hN (N + 1)
  refine ⟨n, ?_, by omega⟩
  change (n : ℝ) ^ ((m : ℝ)⁻¹) < (Erdos322.representationCount k n : ℝ)
  have hcast : (n : ℝ) < (Erdos322.representationCount k n : ℝ) ^ m := by
    exact_mod_cast hn
  have hrpow := Real.rpow_lt_rpow (Nat.cast_nonneg n) hcast (inv_pos.mpr hm_pos)
  have hrhs : ((Erdos322.representationCount k n : ℝ) ^ m) ^ ((m : ℝ)⁻¹) =
      (Erdos322.representationCount k n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      mul_inv_cancel₀ hm_pos.ne', Real.rpow_one]
  rwa [hrhs] at hrpow
