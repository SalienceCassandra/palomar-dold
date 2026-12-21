module

public import Mathlib.Tactic
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section


/-! The exact mixed-support difference criterion of checkpoint 035.
No property of the observation map is needed except additivity. -/
namespace ElasticMathematics.Mixed035
variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup A]
abbrev Vec (ι : Type*) := ι → ℤ

def support (z : Vec ι) : Finset ι := Finset.univ.filter (fun i => z i ≠ 0)
def large (B : ℤ) (z : Vec ι) : Finset ι := Finset.univ.filter (fun i => B < |z i|)

omit [DecidableEq ι] in
@[simp] theorem mem_support (z : Vec ι) (i : ι) : i ∈ support z ↔ z i ≠ 0 := by
  simp [support]
omit [DecidableEq ι] in
@[simp] theorem mem_large (B : ℤ) (z : Vec ι) (i : ι) : i ∈ large B z ↔ B < |z i| := by
  simp [large]

def Admissible (t : ℕ) (B : ℤ) (z : Vec ι) : Prop :=
  (support z).card ≤ t ∧ ∀ i, |z i| ≤ B

def DifferenceAdmissible (t : ℕ) (B : ℤ) (z : Vec ι) : Prop :=
  (support z).card + (large B z).card ≤ 2*t ∧ ∀ i, |z i| ≤ 2*B

theorem mixed_necessary (t : ℕ) (B : ℤ) (e f : Vec ι)
    (he : Admissible t B e) (hf : Admissible t B f) :
    DifferenceAdmissible t B (e-f) := by
  have hs : support (e-f) ⊆ support e ∪ support f := by
    intro i hi
    simp only [mem_support, Pi.sub_apply, Finset.mem_union] at hi ⊢
    by_contra! h
    exact hi (by rw [h.1,h.2,sub_self])
  have hl : large B (e-f) ⊆ support e ∩ support f := by
    intro i hi
    simp only [mem_large, Pi.sub_apply, Finset.mem_inter, mem_support] at hi ⊢
    have he' := he.2 i
    have hf' := hf.2 i
    constructor
    · intro h
      rw [h,zero_sub,abs_neg] at hi
      omega
    · intro h
      rw [h,sub_zero] at hi
      omega
  have hc := Finset.card_union_add_card_inter (support e) (support f)
  have h1 := Finset.card_le_card hs
  have h2 := Finset.card_le_card hl
  refine ⟨?_,?_⟩
  · have he' := he.1
    have hf' := hf.1
    omega
  · intro i
    change |e i - f i| ≤ 2*B
    have h := abs_sub (e i) (f i)
    have h1 := he.2 i
    have h2 := hf.2 i
    omega

/-- Construct the two bounded errors from an allowable signed difference.
The large coordinates occupy both supports; small ones are partitioned. -/
theorem mixed_sufficient (t : ℕ) (B : ℤ) (hB : 0 ≤ B) (z : Vec ι)
    (hz : DifferenceAdmissible t B z) :
    ∃ e f : Vec ι, Admissible t B e ∧ Admissible t B f ∧ z = e-f := by
  let L := large B z
  let S := support z \ L
  have hL : L ⊆ support z := by
    intro i hi
    change i ∈ large B z at hi
    rw [mem_large] at hi
    rw [mem_support]
    intro h
    simp [h] at hi
    omega
  have hcard := Finset.card_sdiff_add_card_eq_card hL
  change S.card + L.card = (support z).card at hcard
  have hc := hz.1
  change (support z).card + L.card ≤ 2*t at hc
  have hLt : L.card ≤ t := by omega
  let k := min S.card (t-L.card)
  obtain ⟨T,hT,hTk⟩ := Finset.exists_subset_card_eq (s := S) (n := k) (min_le_left _ _)
  have hTk' : T.card ≤ t-L.card := by rw [hTk]; exact min_le_right _ _
  have hRest : (S \ T).card ≤ t-L.card := by
    have hh := Finset.card_sdiff_add_card_eq_card hT
    dsimp [k] at hTk
    omega
  let e : Vec ι := fun i =>
    if i ∈ L then (if 0 ≤ z i then B else -B) else
    if i ∈ T then z i else 0
  let f : Vec ι := fun i => e i-z i
  have heS : support e ⊆ L ∪ T := by
    intro i hi
    rw [mem_support] at hi
    rw [Finset.mem_union]
    by_contra! h
    exact hi (by simp [e,h.1,h.2])
  have hfS : support f ⊆ L ∪ (S \ T) := by
    intro i hi
    rw [mem_support] at hi
    rw [Finset.mem_union]
    by_contra! h
    have hnot := h.2
    by_cases hiT : i ∈ T
    · exact hi (by simp [f,e,h.1,hiT])
    · have hiS : i ∉ S := by
        intro hs
        exact hnot (Finset.mem_sdiff.mpr ⟨hs,hiT⟩)
      have hi0 : z i = 0 := by
        by_contra hne
        exact hiS (Finset.mem_sdiff.mpr ⟨(mem_support z i).mpr hne,h.1⟩)
      exact hi (by simp [f,e,h.1,hiT,hi0])
  have heC : (support e).card ≤ t := by
    have h1 := Finset.card_le_card heS
    have h2 := Finset.card_union_le L T
    omega
  have hfC : (support f).card ≤ t := by
    have h1 := Finset.card_le_card hfS
    have h2 := Finset.card_union_le L (S \ T)
    omega
  have hbounds (i : ι) : |e i| ≤ B ∧ |f i| ≤ B := by
    have hzi := abs_le.mp (hz.2 i)
    by_cases hiL : i ∈ L
    · have hll : B < |z i| := (mem_large B z i).mp hiL
      by_cases hsign : 0 ≤ z i
      · rw [abs_of_nonneg hsign] at hll
        simp only [e, f, hiL, ite_true, hsign]
        exact ⟨by rw [abs_of_nonneg hB], abs_le.mpr (by omega)⟩
      · have hn : z i < 0 := by omega
        rw [abs_of_neg hn] at hll
        simp only [e, f, hiL, ite_true, hsign, ite_false]
        exact ⟨by rw [abs_neg,abs_of_nonneg hB], abs_le.mpr (by omega)⟩
    · have hll : |z i| ≤ B := by
        apply le_of_not_gt
        exact fun ha => hiL ((mem_large B z i).mpr ha)
      by_cases hiT : i ∈ T
      · simp [e,f,hiL,hiT,hll,hB]
      · simp [e,f,hiL,hiT,hll,hB]
  refine ⟨e,f,⟨heC,fun i => (hbounds i).1⟩,⟨hfC,fun i => (hbounds i).2⟩,?_⟩
  funext i
  change z i = e i - (e i-z i)
  omega

/-- Exact nonzero-kernel collision characterization for an additive observation. -/
theorem collision_iff (O : Vec ι →+ A) (t : ℕ) (B : ℤ) (hB : 0 ≤ B) :
    (∃ e f : Vec ι, Admissible t B e ∧ Admissible t B f ∧ e ≠ f ∧ O e = O f) ↔
    ∃ z : Vec ι, z ≠ 0 ∧ O z = 0 ∧ DifferenceAdmissible t B z := by
  constructor
  · rintro ⟨e,f,he,hf,hne,ho⟩
    exact ⟨e-f,sub_ne_zero.mpr hne,by rw [map_sub,ho,sub_self],mixed_necessary t B e f he hf⟩
  · rintro ⟨z,hn,ho,hz⟩
    obtain ⟨e,f,he,hf,hzf⟩ := mixed_sufficient t B hB z hz
    refine ⟨e,f,he,hf,?_ ,?_⟩
    · intro h
      apply hn
      rw [hzf,h,sub_self]
    · rw [hzf,map_sub,sub_eq_zero] at ho
      exact ho


end ElasticMathematics.Mixed035
