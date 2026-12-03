import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R2

/-! Proof of step Erdos723.erdos_723.variants.leq_11.R2.H1. -/

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R2.H1 := by
  intro n h1 h2
  have h : ∀ p k : ℕ, Nat.Prime p → 0 < k → IsPrimePow (p ^ k) :=
    fun p k hp hk => ⟨p, k, Nat.prime_iff.mp hp, hk, rfl⟩
  interval_cases n
  · exact Or.inl (h 2 1 (by norm_num) (by norm_num))
  · exact Or.inl (h 3 1 (by norm_num) (by norm_num))
  · exact Or.inl (h 2 2 (by norm_num) (by norm_num))
  · exact Or.inl (h 5 1 (by norm_num) (by norm_num))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (h 7 1 (by norm_num) (by norm_num))
  · exact Or.inl (h 2 3 (by norm_num) (by norm_num))
  · exact Or.inl (h 3 2 (by norm_num) (by norm_num))
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl (h 11 1 (by norm_num) (by norm_num))
