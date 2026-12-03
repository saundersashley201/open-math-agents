import OMAReductions.R_mo_496898_R1

/-! Proof of step mo-496898.R1.H2. -/

theorem OMA.solution : OMA.R_mo_496898_R1.H2 := by
  intro p hp
  have hp_pos : 0 < p := hp.pos
  have hp_two : 2 ≤ p := hp.two_le
  let f : ℕ → Fin p := fun k =>
    ⟨if k = 0 then 0 else (k + 1).factorial % p, by
      split_ifs
      · exact hp_pos
      · exact Nat.mod_lt _ hp_pos⟩
  let S : Finset (Fin p) := (Finset.range (p - 1)).image f
  have hcard : S.card < (Finset.univ : Finset (Fin p)).card := by
    calc S.card
        ≤ (Finset.range (p - 1)).card := Finset.card_image_le
      _ = p - 1 := Finset.card_range (p - 1)
      _ < p := by omega
      _ = (Finset.univ : Finset (Fin p)).card := by simp
  have hex : ∃ c : Fin p, c ∉ S := by
    by_contra hall
    have hsub : (Finset.univ : Finset (Fin p)) ⊆ S := by
      intro x _
      by_contra hx
      exact hall ⟨x, hx⟩
    exact absurd hcard (not_lt_of_ge (Finset.card_le_card hsub))
  obtain ⟨c, hc⟩ := hex
  refine ⟨c, fun n hEq => hc ?_⟩
  by_cases hn : p ≤ n + 2
  · have h0 : (n + 2).factorial % p = 0 :=
      Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial hp_pos hn)
    refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    exact Fin.ext (by simp [f, ← hEq, h0])
  · refine Finset.mem_image.mpr ⟨n + 1, Finset.mem_range.mpr (by omega), ?_⟩
    exact Fin.ext (by simp [f, hEq])
