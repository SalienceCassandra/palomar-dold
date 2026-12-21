module

public import ElasticMathematics.FiniteEdges035
public import ElasticMathematics.Threshold035

@[expose] public section


namespace ElasticMathematics.PeriodBridge035
open Checkpoint035 Edges035 FiniteEdges035 Fourier035 Mixed035 Threshold035
variable (L : ℕ) [NeZero L]

theorem ghost_gcd (a : ℕ → ℤ) (n : ℕ) :
    ghost a (n.gcd L) = ∑ d ∈ L.divisors, if d∣n then (d:ℤ)*a d else 0 := by
  classical
  unfold ghost
  rw [← Finset.sum_filter]
  congr 1
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter]
  have hL : L≠0 := NeZero.ne L
  have hg : n.gcd L≠0 := by simp [hL]
  simp [hL,hg,Nat.dvd_gcd_iff,and_comm]

/-- Finite bounded edge data across one full period are periodic ghosts.
No hypothesis about values beyond the observed interval is needed. -/
theorem bounded_period_representation (D : ℕ)
    (hcover : ∀ d, 0<d → d≤2*D → d∣L)
    (z : ZMod L → ℤ)
    (hedge : EdgesUpTo L (fun n => z (n:ZMod L)))
    (hb : ∀ x, |z x|≤(D:ℤ)) :
    ∃ a : ℕ → ℤ, z = periodicGhost L a := by
  let w : ℕ→ℤ := fun n => z (n:ZMod L)
  have hL : 0<L := Nat.pos_of_ne_zero (NeZero.ne L)
  obtain ⟨a,ha⟩ := (finite_edges_iff_expansion L w).mp hedge
  have hr := finite_gcd_rigidity D L L hL hcover w hedge (fun n _ _ => hb (n:ZMod L))
  refine ⟨a,?_⟩
  funext x
  let n := if x.val=0 then L else x.val
  have hn : 0<n := by
    dsimp [n]
    split_ifs with h
    · exact hL
    · omega
  have hnm : n≤L := by
    dsimp [n]
    split_ifs
    · exact le_rfl
    · exact (ZMod.val_lt x).le
  have hnx : (n:ZMod L)=x := by
    dsimp [n]
    split_ifs with h
    · have hx : x=0 := (ZMod.val_eq_zero x).mp h
      simp [hx]
    · exact ZMod.natCast_zmod_val x
  have hng : 0<n.gcd L := Nat.gcd_pos_of_pos_right _ hL
  have hgd : n.gcd L≤L := Nat.le_of_dvd hL (Nat.gcd_dvd_right n L)
  calc
    z x = w n := by simp [w,hnx]
    _ = w (n.gcd L) := hr n hn hnm
    _ = ghost a (n.gcd L) := (ha _ hng hgd).symm
    _ = periodicGhost L a x := by
      rw [ghost_gcd L a n]
      unfold periodicGhost
      apply Finset.sum_congr rfl
      intro d hd
      have hdL := Nat.dvd_of_mem_divisors hd
      by_cases hx : x.val=0
      · simp [n,hx,hdL]
      · simp [n,hx]

/-- The other direction: any periodic ghost has integral edge data. -/
theorem periodicGhost_edges (a : ℕ→ℤ) :
    Edges (fun n => periodicGhost L a (n:ZMod L)) := by
  have he (n : ℕ) (hn : 0<n) :
      periodicGhost L a (n:ZMod L) = ghost (fun d => if d∣L then a d else 0) n := by
    classical
    unfold periodicGhost ghost
    have hl : L≠0 := NeZero.ne L
    have hd (d : ℕ) (h : d∣L) : d∣(n:ZMod L).val ↔ d∣n := by
      rw [ZMod.val_natCast]
      exact Nat.dvd_mod_iff h
    simp only [mul_ite,mul_zero]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    congr 1
    ext d
    simp only [Finset.mem_filter,Nat.mem_divisors]
    constructor
    · rintro ⟨h,h'⟩
      exact ⟨⟨(hd d h.1).mp h',hn.ne'⟩,h.1⟩
    · rintro ⟨h,h'⟩
      exact ⟨⟨h',hl⟩,(hd d h').mpr h.1⟩
  intro n p hn hp hdiv
  change ((p ^ n.factorization p : ℕ) : ℤ) ∣ periodicGhost L a (n:ZMod L) - periodicGhost L a ((n/p:ℕ):ZMod L)
  rw [he _ hn, he _ (Nat.div_pos (Nat.le_of_dvd hn hdiv) hp.pos)]
  exact ghost_edges _ n p hn hp hdiv

/-- Sharp collision threshold for the actual finite prime-power edge data.
The cover through 4B is needed to compress every bounded error difference. -/
theorem finite_edge_collision (B t : ℕ) (hp : 0<B)
    (hcover : ∀ d, 0<d → d≤4*B → d∣L) :
    (∃ e f : ZMod L→ℤ, Admissible t (B:ℤ) e ∧ Admissible t (B:ℤ) f ∧
      e≠f ∧ EdgesUpTo L (fun n => (e-f) (n:ZMod L))) ↔ L/B≤2*t := by
  have hd : B∣L := hcover B hp (by omega)
  constructor
  · rintro ⟨e,f,he,hf,hn,hE⟩
    have hm := mixed_necessary t (B:ℤ) e f he hf
    have hb : ∀ x, |(e-f) x|≤((2*B:ℕ):ℤ) := by
      intro x
      push_cast
      exact hm.2 x
    obtain ⟨a,ha⟩ := bounded_period_representation L (2*B)
      (fun d hp' hd' => hcover d hp' (by omega)) (e-f) hE hb
    have hne : periodicGhost L a≠0 := by
      rw [← ha]
      exact sub_ne_zero.mpr hn
    rw [ha] at hm
    have hh := (sharp_complete_period L B hp hd).1 a hne hm.2
    exact hh.trans hm.1
  · intro ht
    obtain ⟨a,hn,hb,hc⟩ := (sharp_complete_period L B hp hd).2
    have hx : DifferenceAdmissible t (B:ℤ) (periodicGhost L a) := ⟨by
      change cost (B:ℤ) (periodicGhost L a) ≤ 2*t
      rwa [hc],hb⟩
    obtain ⟨e,f,he,hf,hef⟩ := mixed_sufficient t (B:ℤ) (by omega) _ hx
    refine ⟨e,f,he,hf,?_,?_⟩
    · intro h
      apply hn
      rw [hef,h,sub_self]
    · rw [← hef]
      intro n p hn' _ hp' hd'
      exact periodicGhost_edges L a n p hn' hp' hd'

end ElasticMathematics.PeriodBridge035
