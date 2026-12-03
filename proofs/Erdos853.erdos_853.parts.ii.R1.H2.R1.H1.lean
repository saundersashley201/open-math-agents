import OMAReductions.R_Erdos853_erdos_853_parts_ii_R1_H2_R1

/-! Proof of step Erdos853.erdos_853.parts.ii.R1.H2.R1.H1. -/

open Filter

theorem OMA.solution : OMA.R_Erdos853_erdos_853_parts_ii_R1_H2_R1.H1 := by
  intro h C
  set M : ℕ := Nat.ceil (max C 0)
  obtain ⟨N, hN⟩ := h M
  filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
  dsimp only
  intro hg_pos hg_even hfirst hmin
  have hNn : N ≤ n := le_trans (le_max_left N 1) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hM_bound : M * (Nat.log 2 n + 1) ≤ primeGap (n + 1) :=
    hN n hNn hg_pos hg_even hfirst hmin
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hle_r : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast hlt.le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlog_le : Real.log (n : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 := by
    calc Real.log (n : ℝ)
        ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 n + 1)) := Real.log_le_log hn_pos hle_r
      _ = ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 _
  have hlog2 : Real.log 2 ≤ 1 :=
    (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hlog_nat : Real.log (n : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
    nlinarith [hlog_le, hlog2, (show (0 : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) by positivity)]
  have hCM : C ≤ (M : ℝ) := le_trans (le_max_left C 0) (Nat.le_ceil (max C 0))
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hM_cast : (M : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ (primeGap (n + 1) : ℝ) := by
    exact_mod_cast hM_bound
  calc C * Real.log (n : ℝ)
      ≤ (M : ℝ) * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right hCM hlog_nn
    _ ≤ (M : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hlog_nat (Nat.cast_nonneg M)
    _ ≤ (primeGap (n + 1) : ℝ) := hM_cast
