import OMAStatements.S_mo_182470

namespace OMA.P_mo_182470

open OMA.S_mo_182470

/-- Right-continuous unit step function jumping from `0` to `1` at `a`. -/
noncomputable def stepFn (a : ℝ) (t : ℝ) : ℝ :=
  if a ≤ t then 1 else 0

lemma isCadlag_stepFn (a : ℝ) : IsCadlag (stepFn a) := by
  constructor
  · intro t _
    by_cases h : a ≤ t
    · have hev : ∀ᶠ s in nhdsWithin t (Set.Ici t), stepFn a s = stepFn a t := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp only [stepFn, h, le_trans h hs, ↓reduceIte]
      exact ContinuousWithinAt.congr_of_eventuallyEq continuousWithinAt_const hev rfl
    · push Not at h
      have hopen : Set.Iio a ∈ nhdsWithin t (Set.Ici t) :=
        nhdsWithin_le_nhds (isOpen_Iio.mem_nhds h)
      have hev : ∀ᶠ s in nhdsWithin t (Set.Ici t), stepFn a s = stepFn a t := by
        filter_upwards [hopen] with s hs
        have hns : ¬ a ≤ s := not_le.mpr hs
        have hnt : ¬ a ≤ t := not_le.mpr h
        simp only [stepFn, hns, hnt, ↓reduceIte]
      exact ContinuousWithinAt.congr_of_eventuallyEq continuousWithinAt_const hev rfl
  · intro t _
    by_cases h : t ≤ a
    · refine ⟨0, ?_⟩
      have hev : ∀ᶠ s in nhdsWithin t (Set.Iio t), stepFn a s = 0 := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hns : ¬ a ≤ s := not_le.mpr (lt_of_lt_of_le hs h)
        simp only [stepFn, hns, ↓reduceIte]
      exact tendsto_const_nhds.congr' (hev.mono fun _ hs => hs.symm)
    · push Not at h
      refine ⟨1, ?_⟩
      have hopen : Set.Ioi a ∈ nhdsWithin t (Set.Iio t) :=
        nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds h)
      have hev : ∀ᶠ s in nhdsWithin t (Set.Iio t), stepFn a s = 1 := by
        filter_upwards [hopen] with s hs
        have has : a ≤ s := le_of_lt hs
        simp only [stepFn, has, ↓reduceIte]
      exact tendsto_const_nhds.congr' (hev.mono fun _ hs => hs.symm)

lemma supNorm_nonneg (h : ℝ → ℝ) (hbdd : BddAbove ((fun t => |h t|) '' Set.Icc (0 : ℝ) 1)) :
    0 ≤ supNorm h := by
  have hmem : |h 0| ∈ (fun t => |h t|) '' Set.Icc (0 : ℝ) 1 :=
    ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩
  exact le_trans (abs_nonneg _) (le_csSup hbdd hmem)

lemma bddAbove_step_diff (a b : ℝ) (lam : ℝ → ℝ) :
    BddAbove ((fun t => |stepFn a (lam t) - stepFn b t|) '' Set.Icc (0 : ℝ) 1) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨t, _, rfl⟩
  dsimp [stepFn]
  split_ifs <;> norm_num

lemma bddAbove_timeChange_sub_id {lam : ℝ → ℝ} (hlam : IsTimeChange lam) :
    BddAbove ((fun t => |lam t - t|) '' Set.Icc (0 : ℝ) 1) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have h0 : 0 ≤ lam t := by
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · rw [hlam.2.2.1]
    · rw [← hlam.2.2.1]
      exact le_of_lt (hlam.2.1 ⟨le_rfl, by norm_num⟩ ht hlt)
  have h1 : lam t ≤ 1 := by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · rw [hlam.2.2.2]
    · rw [← hlam.2.2.2]
      exact le_of_lt (hlam.2.1 ht ⟨by norm_num, le_rfl⟩ hlt)
  rw [abs_le]
  constructor <;> linarith [ht.1, ht.2]

/-- Piecewise-linear time change sending `0 ↦ 0`, `1/2 - ε ↦ 1/2`, and `1 ↦ 1`. -/
noncomputable def plTimeChange (ε : ℝ) (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 - ε then (1 / 2) / (1 / 2 - ε) * t
  else 1 / 2 + (1 / 2) / (1 / 2 + ε) * (t - (1 / 2 - ε))

lemma isTimeChange_pl {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    IsTimeChange (plTimeChange ε) := by
  have hd1 : 0 < 1 / 2 - ε := by linarith
  have hd2 : 0 < 1 / 2 + ε := by linarith
  have hagree : ∀ t : ℝ, t = 1 / 2 - ε →
      (1 / 2) / (1 / 2 - ε) * t = 1 / 2 + (1 / 2) / (1 / 2 + ε) * (t - (1 / 2 - ε)) := by
    intro t ht
    subst ht
    rw [div_mul_cancel₀ _ (ne_of_gt hd1), sub_self, mul_zero, add_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hcont : Continuous (plTimeChange ε) := by
      unfold plTimeChange
      exact Continuous.if_le (continuous_const.mul continuous_id)
        (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
        continuous_id continuous_const hagree
    exact hcont.continuousOn
  · intro x _ y _ hxy
    dsimp [plTimeChange]
    split_ifs with hx hy hy
    · exact mul_lt_mul_of_pos_left hxy (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hd1)
    · push Not at hy
      have h1 : (1 / 2) / (1 / 2 - ε) * x ≤ 1 / 2 := by
        have hle := mul_le_mul_of_nonneg_left hx (le_of_lt (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hd1))
        have heq : (1 / 2) / (1 / 2 - ε) * (1 / 2 - ε) = 1 / 2 :=
          div_mul_cancel₀ _ (ne_of_gt hd1)
        linarith
      have h2 : 1 / 2 < 1 / 2 + (1 / 2) / (1 / 2 + ε) * (y - (1 / 2 - ε)) := by
        have hp : 0 < (1 / 2) / (1 / 2 + ε) * (y - (1 / 2 - ε)) :=
          mul_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hd2) (by linarith)
        linarith
      linarith
    · linarith
    · have hlt : (1 / 2) / (1 / 2 + ε) * (x - (1 / 2 - ε)) <
          (1 / 2) / (1 / 2 + ε) * (y - (1 / 2 - ε)) :=
        mul_lt_mul_of_pos_left (by linarith) (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hd2)
      linarith
  · dsimp [plTimeChange]
    rw [if_pos (by linarith)]
    ring
  · dsimp [plTimeChange]
    rw [if_neg (by linarith)]
    rw [show (1 : ℝ) - (1 / 2 - ε) = 1 / 2 + ε by ring, div_mul_cancel₀ _ (ne_of_gt hd2)]
    norm_num

lemma pl_ge_half_iff {ε t : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    1 / 2 ≤ plTimeChange ε t ↔ 1 / 2 - ε ≤ t := by
  have hd1 : 0 < 1 / 2 - ε := by linarith
  have hd2 : 0 < 1 / 2 + ε := by linarith
  dsimp [plTimeChange]
  split_ifs with ht
  · constructor
    · intro hle
      have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hd1)
      have hrhs : (1 / 2) / (1 / 2 - ε) * t * (1 / 2 - ε) = (1 / 2) * t := by
        rw [mul_right_comm, div_mul_cancel₀ _ (ne_of_gt hd1)]
      linarith
    · intro hge
      have hteq : t = 1 / 2 - ε := le_antisymm ht hge
      rw [hteq, div_mul_cancel₀ _ (ne_of_gt hd1)]
  · push Not at ht
    constructor
    · intro _; linarith
    · intro _
      have hp : 0 ≤ (1 / 2) / (1 / 2 + ε) * (t - (1 / 2 - ε)) :=
        mul_nonneg (le_of_lt (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hd2)) (by linarith)
      linarith

lemma abs_pl_sub_id_le {ε t : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |plTimeChange ε t - t| ≤ ε := by
  have hd1 : 0 < 1 / 2 - ε := by linarith
  have hd2 : 0 < 1 / 2 + ε := by linarith
  dsimp [plTimeChange]
  split_ifs with hle
  · have heq : (1 / 2) / (1 / 2 - ε) * t - t = ε * t / (1 / 2 - ε) := by
      rw [eq_div_iff (ne_of_gt hd1), sub_mul, mul_right_comm, div_mul_cancel₀ _ (ne_of_gt hd1)]
      ring
    rw [heq, abs_of_nonneg (div_nonneg (mul_nonneg (le_of_lt hε0) ht.1) (le_of_lt hd1))]
    rw [div_le_iff₀ hd1]
    nlinarith
  · push Not at hle
    have heq : 1 / 2 + (1 / 2) / (1 / 2 + ε) * (t - (1 / 2 - ε)) - t =
        ε * (1 - t) / (1 / 2 + ε) := by
      rw [eq_div_iff (ne_of_gt hd2), sub_mul, add_mul, mul_right_comm, div_mul_cancel₀ _ (ne_of_gt hd2)]
      ring
    rw [heq, abs_of_nonneg (div_nonneg (mul_nonneg (le_of_lt hε0) (by linarith [ht.2])) (le_of_lt hd2))]
    rw [div_le_iff₀ hd2]
    nlinarith

lemma rho1_le_eps {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    rho1 (stepFn (1 / 2)) (stepFn (1 / 2 - ε)) ≤ ε := by
  unfold rho1
  have hval : |stepFn (1 / 2) (1 / 2) - stepFn (1 / 2 - ε) (1 / 2)| = 0 := by
    simp [stepFn, le_of_lt hε0]
  rw [hval, add_zero]
  unfold rho
  have hbdd : BddBelow {r : ℝ | ∃ lam : ℝ → ℝ, IsTimeChange lam ∧
      r = max (supNorm (fun t => stepFn (1 / 2) (lam t) - stepFn (1 / 2 - ε) t))
              (supNorm (fun t => lam t - t))} := by
    refine ⟨0, ?_⟩
    rintro r ⟨lam, hlam, rfl⟩
    exact le_trans (supNorm_nonneg _ (bddAbove_step_diff _ _ _)) (le_max_left _ _)
  have hmem : max (supNorm (fun t => stepFn (1 / 2) (plTimeChange ε t) - stepFn (1 / 2 - ε) t))
      (supNorm (fun t => plTimeChange ε t - t)) ∈
      {r : ℝ | ∃ lam : ℝ → ℝ, IsTimeChange lam ∧
        r = max (supNorm (fun t => stepFn (1 / 2) (lam t) - stepFn (1 / 2 - ε) t))
                (supNorm (fun t => lam t - t))} :=
    ⟨plTimeChange ε, isTimeChange_pl hε0 hε1, rfl⟩
  refine le_trans (csInf_le hbdd hmem) ?_
  refine max_le ?_ ?_
  · unfold supNorm
    refine csSup_le (Set.Nonempty.image _ ⟨0, ⟨le_rfl, by norm_num⟩⟩) ?_
    rintro _ ⟨t, _, rfl⟩
    dsimp only
    have heq : stepFn (1 / 2) (plTimeChange ε t) = stepFn (1 / 2 - ε) t := by
      simp only [stepFn, pl_ge_half_iff hε0 hε1]
    rw [heq, sub_self, abs_zero]
    exact le_of_lt hε0
  · unfold supNorm
    refine csSup_le (Set.Nonempty.image _ ⟨0, ⟨le_rfl, by norm_num⟩⟩) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact abs_pl_sub_id_le hε0 hε1 ht

lemma one_le_rho2 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    1 ≤ rho2 (stepFn (1 / 2)) (stepFn (1 / 2 - ε)) := by
  unfold rho2
  have hne : ({r : ℝ | ∃ lam : ℝ → ℝ, IsTimeChange lam ∧ lam (1 / 2) = 1 / 2 ∧
      r = max (supNorm (fun t => stepFn (1 / 2) (lam t) - stepFn (1 / 2 - ε) t))
              (supNorm (fun t => lam t - t))}).Nonempty := by
    refine ⟨_, id, ⟨continuousOn_id, fun _ _ _ _ h => h, rfl, rfl⟩, rfl, rfl⟩
  refine le_csInf hne ?_
  rintro r ⟨lam, hlam, hhalf, rfl⟩
  refine le_trans ?_ (le_max_left _ _)
  unfold supNorm
  have htmem : (1 / 2 - ε : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hlt : lam (1 / 2 - ε) < 1 / 2 := by
    conv_rhs => rw [← hhalf]
    exact hlam.2.1 htmem (show (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num) (by linarith)
  have hdiff : |stepFn (1 / 2) (lam (1 / 2 - ε)) - stepFn (1 / 2 - ε) (1 / 2 - ε)| = 1 := by
    have hns : ¬ (1 / 2 : ℝ) ≤ lam (1 / 2 - ε) := not_le.mpr hlt
    simp only [stepFn, hns, le_rfl, ↓reduceIte]
    norm_num
  conv_lhs => rw [← hdiff]
  exact le_csSup (bddAbove_step_diff _ _ _) ⟨1 / 2 - ε, htmem, rfl⟩

end OMA.P_mo_182470

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_182470.main) := by
  rintro ⟨c, C, hc, _, hbound⟩
  let ε : ℝ := min (c / 2) (1 / 8)
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε1 : ε < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hεc : ε ≤ c / 2 := min_le_left _ _
  have h1 := (hbound (OMA.P_mo_182470.stepFn (1 / 2)) (OMA.P_mo_182470.stepFn (1 / 2 - ε))
    (OMA.P_mo_182470.isCadlag_stepFn _) (OMA.P_mo_182470.isCadlag_stepFn _)).1
  have hle := OMA.P_mo_182470.rho1_le_eps hε0 hε1
  have hge := OMA.P_mo_182470.one_le_rho2 hε0 hε1
  nlinarith
