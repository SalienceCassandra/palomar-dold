module

public import Observation.Exponents

@[expose] public section


/-! Literal normalized logarithm limits for entropy and both minimum costs. -/
namespace Observation.Universe
open Filter
open scoped Topology
noncomputable section

def qFixed (a : ℕ → ℕ) (D : ℕ) (pos : Bool) := sInf {q | Fixed a D pos q}
def qAdaptive (a : ℕ → ℕ) (D : ℕ) (pos : Bool) := sInf {q | Adaptive a D pos q}

def HasExponent (u : ℕ → ℝ) (r : ℝ) : Prop :=
  Tendsto (fun D : ℕ => Real.log (u D) / Real.log D) atTop (𝓝 r)

theorem normalized {u : ℕ → ℝ} {r : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ D : ℕ in atTop,
      (D:ℝ)^(r-ε) ≤ u D ∧ u D ≤ (D:ℝ)^(r+ε)) : HasExponent u r := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [eventually_gt_atTop 1, h (ε/2) (by positivity)] with D hd hu
  have hd1 : (1:ℝ) < D := by exact_mod_cast hd
  have hp : (0:ℝ) < D := by linarith
  have hl := Real.log_pos hd1
  have h1 := Real.log_le_log (Real.rpow_pos_of_pos hp _) hu.1
  have h2 := Real.log_le_log ((Real.rpow_pos_of_pos hp _).trans_le hu.1) hu.2
  rw [Real.log_rpow hp] at h1 h2
  rw [Real.dist_eq,abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ hl]
    nlinarith
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ hl]
    nlinarith

theorem observation_limits (a : ℕ → ℕ) (ha : ∀ i, 0 < i → 0 < a i)
    (α : ℝ) (hα : 0 < α)
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, (d:ℝ)^(α-ε) ≤ (a d:ℝ))
    (hw : ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, (a d:ℝ) ≤ (d:ℝ)^(α+ε))
    (pos : Bool) :
    HasExponent (fun D => entropy a D pos) (rate α pos) ∧
    HasExponent (fun D => qFixed a D pos) (rate α pos) ∧
    HasExponent (fun D => qAdaptive a D pos) (rate α pos) := by
  have H := observation_exponents a ha α hα hl hw pos
  refine ⟨normalized ?_,normalized ?_,normalized ?_⟩
  · intro ε he
    exact (H ε he).mono fun _ h => h.2.1
  · intro ε he
    filter_upwards [H ε he] with D h
    obtain ⟨q,hq,hf,_⟩ := h.2.2.1
    have hm : Fixed a D pos (qFixed a D pos) :=
      Nat.sInf_mem (show {q | Fixed a D pos q}.Nonempty from ⟨q,hf⟩)
    have hle : qFixed a D pos ≤ q := Nat.sInf_le (s:={q | Fixed a D pos q}) hf
    exact ⟨h.2.2.2 _ (Or.inl hm), (Nat.cast_le.mpr hle).trans hq⟩
  · intro ε he
    filter_upwards [H ε he] with D h
    obtain ⟨q,hq,_,ht⟩ := h.2.2.1
    have hm : Adaptive a D pos (qAdaptive a D pos) :=
      Nat.sInf_mem (show {q | Adaptive a D pos q}.Nonempty from ⟨q,ht⟩)
    have hle : qAdaptive a D pos ≤ q := Nat.sInf_le (s:={q | Adaptive a D pos q}) ht
    exact ⟨h.2.2.2 _ (Or.inr hm), (Nat.cast_le.mpr hle).trans hq⟩

end
end Observation.Universe
