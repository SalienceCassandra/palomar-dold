module

public import ElasticMathematics.PeriodBridge035
public import ElasticMathematics.LeastPeriod035
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

@[expose] public section


/-! Exact finite inversion, bounded completion, and a family of late failures. -/
namespace ElasticMathematics.Completion035
open Checkpoint035 Edges035 FiniteEdges035 PeriodBridge035
open scoped BigOperators

/-- Only coefficients 1 through N may be claimed unique on a finite prefix. -/
theorem finite_unique (N : ℕ) (a b : ℕ → ℤ)
    (h : ∀ i, 0 < i → i≤N → ghost a i=ghost b i) :
    ∀ i, 0 < i → i≤N → a i=b i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi hin
    have he := leading_difference a b i hi (fun j hj hji => ih j hji hj (by omega))
    rw [h i hi hin, sub_self] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left (by exact_mod_cast hi.ne'))

theorem inversion (N : ℕ) (w a : ℕ→ℤ)
    (hw : ∀ i, 0 < i → i≤N → ghost a i=w i) (n : ℕ) (hn : 0<n) (h : n≤N) :
    (∑ x ∈ n.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 * w x.2) =
      (n:ℤ)*a n := by
  have hs : ∀ i j : ℕ, i∣j → j∈Set.Icc 1 N → i∈Set.Icc 1 N := by
    intro i j hij hj
    exact ⟨Nat.pos_of_dvd_of_pos hij hj.1, (Nat.le_of_dvd hj.1 hij).trans hj.2⟩
  have hh := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on
    (f:=fun i : ℕ => (i:ℤ)*a i) (g:=w) (Set.Icc 1 N) hs).mp
      (fun i hi hiN => hw i hi hiN.2) n hn ⟨hn,h⟩
  simpa using hh

/-- The value at zero is a convention, not an observation. -/
def Extends (D N : ℕ) (w u : ℕ→ℤ) : Prop :=
  u 0=0 ∧ Edges u ∧ (∀ n, 0<n → |u n|≤(D:ℤ)) ∧ (∀ n, 0<n → n≤N → u n=w n)

def extension (L : ℕ) (w : ℕ→ℤ) (n : ℕ) : ℤ := if n=0 then 0 else w (n.gcd L)

theorem full_extension (D L N : ℕ) (hL : 0<L) (hLN : L≤N)
    (hc : ∀ d, 0<d → d≤2*D → d∣L)
    (w : ℕ→ℤ) (hw : EdgesUpTo N w) (hb : ∀ n, 0<n → n≤N → |w n|≤(D:ℤ)) :
    Extends D N w (extension L w) := by
  let : NeZero L := ⟨hL.ne'⟩
  obtain ⟨a,ha⟩ := (finite_edges_iff_expansion N w).mp hw
  let b : ℕ→ℤ := fun d => if d∣L then a d else 0
  have hrep (n : ℕ) (hn : 0<n) : extension L w n = ghost b n := by
    rw [extension,ite_eq_right hn.ne', ← ha _ (Nat.gcd_pos_of_pos_right _ hL)
      ((Nat.le_of_dvd hL (Nat.gcd_dvd_right n L)).trans hLN),ghost_gcd L a n]
    unfold ghost b
    simp only [mul_ite,mul_zero]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    congr 1
    ext d
    simp [Nat.mem_divisors,hL.ne',hn.ne',and_comm]
  refine ⟨by simp [extension],(edges_iff_expansion _).mpr ⟨b, fun n hn => (hrep n hn).symm⟩,?_,?_⟩
  · intro n hn
    rw [extension,ite_eq_right hn.ne']
    exact hb _ (Nat.gcd_pos_of_pos_right _ hL)
      ((Nat.le_of_dvd hL (Nat.gcd_dvd_right n L)).trans hLN)
  · intro n hn hnm
    rw [extension,ite_eq_right hn.ne']
    exact (finite_gcd_rigidity D L N hL hc w hw hb n hn hnm).symm

theorem at_most_one (D N : ℕ) (h : 2*D ≤ N) (w u v : ℕ→ℤ)
    (hu : Extends D N w u) (hv : Extends D N w v) : u=v := by
  obtain ⟨a,ha⟩ := (edges_iff_expansion u).mp hu.2.1
  obtain ⟨b,hb⟩ := (edges_iff_expansion v).mp hv.2.1
  funext n
  by_cases h0 : n=0
  · rw [h0,hu.1,hv.1]
  have hn : 0<n := Nat.pos_of_ne_zero h0
  rw [← ha n hn,← hb n hn]
  exact bounded_prefix_values D a b
    (fun i hi => by rw [ha i hi]; exact hu.2.2.1 i hi)
    (fun i hi => by rw [hb i hi]; exact hv.2.2.1 i hi)
    (fun i hi hid => by rw [ha i hi,hb i hi,hu.2.2.2 i hi (hid.trans h),
      hv.2.2.2 i hi (hid.trans h)]) n hn

theorem unique_extension (D N : ℕ) (h : universalPeriod D ≤ N)
    (w : ℕ→ℤ) (hw : EdgesUpTo N w) (hb : ∀ n, 0<n → n≤N → |w n|≤(D:ℤ)) :
    ∃! u, Extends D N w u := by
  have hL := universalPeriod_pos D
  have hh : 2*D ≤ N := by
    by_cases h0 : 2*D=0
    · omega
    exact (Nat.le_of_dvd hL (divides_universalPeriod D _ (by omega) le_rfl)).trans h
  have he := full_extension D _ N hL h (divides_universalPeriod D) w hw hb
  exact ⟨_,he,fun u hu => at_most_one D N hh w u _ hu he⟩

/-- A finite criterion valid even when N is shorter than the universal period. -/
theorem completion_iff (D N : ℕ) (w : ℕ→ℤ) :
    (∃ u, Extends D N w u) ↔
    ∃ v : ℕ→ℤ, EdgesUpTo (max N (universalPeriod D)) v ∧
      (∀ i, 0 < i → i≤max N (universalPeriod D) → |v i|≤(D:ℤ)) ∧
      ∀ i, 0 < i → i≤N → v i=w i := by
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨u,fun i p hi _ => hu.2.1 i p hi, fun i hi _ => hu.2.2.1 i hi,hu.2.2.2⟩
  · rintro ⟨v,he,hb,hv⟩
    obtain ⟨u,hu,_⟩ := unique_extension D _ (le_max_right N _) v he hb
    exact ⟨u,hu.1,hu.2.1,hu.2.2.1, fun i hi hin =>
      (hu.2.2.2 i hi (hin.trans (le_max_left _ _))).trans (hv i hi hin)⟩

end ElasticMathematics.Completion035
