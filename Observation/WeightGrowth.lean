module

public import Observation.Positive
public import Mathlib.Tactic.Positivity

@[expose] public section


/-!
# Arbitrary power-law weights, including nonmonotone sequences
We derive both optimal prefix exponents and the entropy lower bound for
nonnegative coefficients. All asymptotic statements are eventual results.
-/

namespace Observation.WeightGrowth
open Filter Finset

/-- Earlier exceptional weights are absorbed uniformly by looking far enough. -/
theorem uniform (a : ℕ → ℕ) (α : ℝ) (hα : 0 < α)
    (hw : ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, (a d : ℝ) ≤ (d:ℝ)^(α+ε))
    (θ : ℝ) (hθ : α < θ) :
    ∀ᶠ m : ℕ in atTop, ∀ i ≤ m, (a i : ℝ) ≤ (m:ℝ)^θ := by
  have hpos := hα.trans hθ
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hw (θ-α) (sub_pos.mpr hθ))
  have ht : Tendsto (fun m : ℕ => (m:ℝ)^θ) atTop atTop :=
    (tendsto_rpow_atTop hpos).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (((range N).sup a : ℕ):ℝ))] with m h
  intro i hi
  rcases lt_or_ge i N with hlt|hge
  · have hle : a i ≤ (range N).sup a := le_sup (mem_range.mpr hlt)
    exact (Nat.cast_le.mpr hle).trans h
  · have hz := hN i hge
    rw [show α + (θ-α) = θ by ring] at hz
    exact hz.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hi) hpos.le)

/-- A single block estimate interpolates between packing and prefix witnesses. -/
theorem block (a : ℕ → ℕ) (α : ℝ) (hα : 0 < α)
    (hw : ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, (a d : ℝ) ≤ (d:ℝ)^(α+ε))
    (s : ℝ) (hs : 0 ≤ s) (β : ℝ) (hβ : β < 1/(α+s)) :
    ∀ᶠ D : ℕ in atTop, ∃ m : ℕ, 0 < m ∧ (D:ℝ)^β ≤ m * Real.log 2 ∧
      ∃ B : ℝ, (∀ i ≤ m, (a i : ℝ) ≤ B) ∧ (m:ℝ)^s * B ≤ D := by
  have hap := add_pos_of_pos_of_nonneg hα hs
  obtain ⟨γ, hγl, hγu⟩ := exists_between
    (max_lt hβ (by positivity : (0 : ℝ) < 1/(α+s)))
  have hγ : 0 < γ := (le_max_right _ _).trans_lt hγl
  have hγβ : β < γ := (le_max_left _ _).trans_lt hγl
  let θ := 1/γ-s
  have hθ : α < θ := by
    have hx := (lt_one_div hγ hap).mp hγu
    dsimp [θ]
    linarith
  obtain ⟨N,hN⟩ := eventually_atTop.mp (uniform a α hα hw θ hθ)
  have hlog := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have ht : Tendsto (fun D : ℕ => (D:ℝ)^γ) atTop atTop :=
    (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun D : ℕ => (D:ℝ)^(γ-β)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hγβ)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (N+1:ℝ)),
    hu.eventually (eventually_ge_atTop (2/Real.log 2)), eventually_gt_atTop 0]
    with D h1 h2 hp
  let m := ⌊(D:ℝ)^γ⌋₊
  have hp' : 0 < (D:ℝ) := Nat.cast_pos.mpr hp
  have hNm : N+1 ≤ m := Nat.le_floor (by rw [Nat.cast_add, Nat.cast_one]; exact h1)
  have hmp : 0 < m := by omega
  have hpM : (1:ℝ) ≤ m := by exact_mod_cast hmp
  have h3 : (D:ℝ)^γ ≤ 2 * (m:ℝ) := by
    have hlt : (D:ℝ)^γ < (m:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have h4 := mul_le_mul_of_nonneg_right h3 hlog.le
  rw [Real.rpow_sub hp'] at h2
  have h5 := (div_le_div_iff₀ hlog (Real.rpow_pos_of_pos hp' β)).mp h2
  refine ⟨m, hmp, by linarith only [h4,h5], (m:ℝ)^θ, hN m (by omega), ?_⟩
  rw [← Real.rpow_add (by linarith : 0 < (m:ℝ)), show s + θ = 1/γ by unfold θ; ring]
  have hm : (m:ℝ) ≤ (D:ℝ)^γ := Nat.floor_le (Real.rpow_pos_of_pos hp' _).le
  calc
    _ ≤ ((D:ℝ)^γ)^(1/γ) := Real.rpow_le_rpow (Nat.cast_nonneg _) hm (by positivity)
    _ = D := by rw [← Real.rpow_mul hp'.le, mul_div_cancel₀ _ hγ.ne', Real.rpow_one]

theorem entropy_lower (a : ℕ → ℕ) (ha : ∀ i, 0 < i → 0 < a i)
    (α : ℝ) (hα : 0 < α)
    (hw : ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, (a d : ℝ) ≤ (d:ℝ)^(α+ε))
    (β : ℝ) (hβ : β < 1/(α+1)) :
    ∀ᶠ D : ℕ in atTop, ∃ F : Finset (ℕ → ℤ), (D : ℝ)^β ≤ Real.log F.card ∧
      ∀ w ∈ F, ∃ b, Prefix.Positive a D b ∧ w = Prefix.word a b := by
  filter_upwards [block a α hα hw 1 zero_le_one β hβ] with D h
  obtain ⟨m,_,hsize,B,hB,hD⟩ := h
  rw [Real.rpow_one] at hD
  have hcard : (Finset.Icc 1 m).card = m := by simp
  have hs : ∑ i ∈ Finset.Icc 1 m, a i ≤ D := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_sum]
    apply (Finset.sum_le_card_nsmul _ _ B (fun i hi => hB i (Finset.mem_Icc.mp hi).2)).trans
    rw [hcard, nsmul_eq_mul]
    exact hD
  obtain ⟨F,hF,hff⟩ := Positive.family a ha D
    (Finset.Icc 1 m) (fun _ hi => (Finset.mem_Icc.mp hi).1) hs
  refine ⟨F, ?_, hff⟩
  rw [hF,hcard,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  exact hsize

/-- A lower power law rules out any large eligible index. -/
theorem eligible_upper (a : ℕ → ℕ) (α : ℝ) (hα : 0 < α)
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, (d:ℝ)^(α-ε) ≤ (a d : ℝ))
    (β : ℝ) (hβ : 1/α < β) :
    ∀ᶠ D : ℕ in atTop, ∀ i, a i ≤ 2 * D → (i : ℝ) ≤ (D : ℝ)^β := by
  have hpos : 0 < β := lt_trans (by positivity : (0 : ℝ) < 1/α) hβ
  obtain ⟨θ,h1,h2⟩ := exists_between ((one_div_lt hα hpos).mp hβ)
  have hθ : 0 < θ := lt_trans (by positivity : (0 : ℝ) < 1/β) h1
  have hb : 1 < β * θ := by rw [mul_comm]; exact (div_lt_iff₀ hpos).mp h1
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hl (α-θ) (sub_pos.mpr h2))
  have ht : Tendsto (fun D : ℕ => (D:ℝ)^β) atTop atTop :=
    (tendsto_rpow_atTop hpos).comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun D : ℕ => (D:ℝ)^(β*θ-1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hb)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (N:ℝ)),
    hu.eventually (eventually_ge_atTop 2), eventually_gt_atTop 0] with D hn hg hp
  intro i hi
  rcases lt_or_ge i N with hlt | hge
  · exact (Nat.cast_le.mpr hlt.le).trans hn
  · have hd := hN i hge
    rw [show α - (α-θ) = θ by ring] at hd
    have hp' : 0 < (D:ℝ) := Nat.cast_pos.mpr hp
    apply (Real.rpow_le_rpow_iff (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hp' β).le hθ).mp
    rw [← Real.rpow_mul hp'.le]
    rw [Real.rpow_sub hp', Real.rpow_one] at hg
    exact hd.trans ((show (a i:ℝ) ≤ 2*(D:ℝ) by exact_mod_cast hi).trans
      ((le_div_iff₀ hp').mp hg))

noncomputable def cutoff (a : ℕ → ℕ) (M : ℕ) : ℕ :=
  sSup {i : ℕ | 0 < i ∧ a i ≤ M}

/-- A common estimate for all diameters between D and 2D. -/
theorem cutoff_rates (a : ℕ → ℕ) (α : ℝ) (hα : 0 < α)
    (hw : ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, (a d : ℝ) ≤ (d:ℝ)^(α+ε))
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, (d:ℝ)^(α-ε) ≤ (a d : ℝ))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ M : ℕ, D ≤ M → M ≤ 2*D →
      IsGreatest {i : ℕ | 0 < i ∧ a i ≤ M} (cutoff a M) ∧
      (D:ℝ)^(1/α - ε) ≤ (cutoff a M : ℝ) ∧
      (cutoff a M : ℝ) ≤ (D:ℝ)^(1/α + ε) := by
  filter_upwards [eligible_upper a α hα hl (1/α+ε) (by linarith),
    block a α hα hw 0 le_rfl (1/α-ε) (by rw [add_zero]; linarith)] with D hu hb
  intro M hDM hMD
  obtain ⟨m,hm,hs,B,hB,hD⟩ := hb
  rw [Real.rpow_zero, one_mul] at hD
  have hmM : a m ≤ M := Nat.le_trans (Nat.cast_le (α := ℝ) |>.mp
    ((hB m le_rfl).trans hD)) hDM
  have hmem : m ∈ {i : ℕ | 0 < i ∧ a i ≤ M} := ⟨hm,hmM⟩
  have hbd : BddAbove {i : ℕ | 0 < i ∧ a i ≤ M} :=
    ⟨⌊(D:ℝ)^(1/α+ε)⌋₊, fun i hi => Nat.le_floor (hu i (hi.2.trans hMD))⟩
  have hmax : IsGreatest {i : ℕ | 0 < i ∧ a i ≤ M} (cutoff a M) :=
    ⟨Nat.sSup_mem ⟨m,hmem⟩ hbd, fun _ hi => le_csSup hbd hi⟩
  refine ⟨hmax, ?_, hu _ (hmax.1.2.trans hMD)⟩
  have hlog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  exact hs.trans ((mul_le_of_le_one_right (Nat.cast_nonneg _) hlog).trans
    (Nat.cast_le.mpr (hmax.2 hmem)))

/-- The exact optima for both classes have growth exponent 1/α.
This statement also ensures existence of both finite optima eventually. -/
theorem prefix_rates (a : ℕ → ℕ) (ha : ∀ i, 0 < i → 0 < a i) (ha1 : a 1 = 1)
    (α : ℝ) (hα : 0 < α)
    (hw : ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, (a d : ℝ) ≤ (d:ℝ)^(α+ε))
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, (d:ℝ)^(α-ε) ≤ (a d : ℝ))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ D : ℕ in atTop,
      IsLeast {N : ℕ | Prefix.Identifies a (Prefix.Signed a D) N} (cutoff a (2*D)) ∧
      IsLeast {N : ℕ | Prefix.Identifies a (Prefix.Positive a D) N} (cutoff a D) ∧
      (D:ℝ)^(1/α-ε) ≤ (cutoff a D : ℝ) ∧
      cutoff a D ≤ cutoff a (2*D) ∧
      (cutoff a (2*D) : ℝ) ≤ (D:ℝ)^(1/α+ε) := by
  filter_upwards [cutoff_rates a α hα hw hl ε he] with D h
  obtain ⟨hp,hl',_⟩ := h D le_rfl (by omega)
  obtain ⟨hs,_,hu'⟩ := h (2*D) (by omega) le_rfl
  exact ⟨Prefix.signed_optimal a ha ha1 D _ hs,
    Prefix.positive_optimal a ha D _ hp, hl',
    hs.2 ⟨hp.1.1, hp.1.2.trans (by omega)⟩, hu'⟩

end Observation.WeightGrowth
