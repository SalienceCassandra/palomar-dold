module

public import ElasticMathematics.Checkpoint035
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.GCDMonoid.Finset

@[expose] public section


/-! Integral prime-power edge congruences, constructive inversion, and period rigidity. -/
namespace ElasticMathematics.Edges035
open Checkpoint035
open scoped BigOperators

def Edges (w : ℕ → ℤ) : Prop :=
  ∀ n p : ℕ, 0 < n → p.Prime → p ∣ n →
    ((p ^ n.factorization p : ℕ) : ℤ) ∣ w n - w (n/p)

theorem edge_divisor (n p d : ℕ) (hn : 0<n) (hp : p.Prime) (hpn : p∣n)
    (hd : d∣n) (hnd : ¬ d∣n/p) : p ^ n.factorization p ∣ d := by
  have hn' : 0<n/p := Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos
  have hd' : 0<d := Nat.pos_of_dvd_of_pos hd hn
  have hle := (Nat.factorization_le_iff_dvd hd'.ne' hn.ne').mpr hd
  apply (hp.pow_dvd_iff_le_factorization hd'.ne').mpr
  by_contra! h
  apply hnd
  apply (Nat.factorization_prime_le_iff_dvd hd'.ne' hn'.ne').mp
  intro q hq
  rw [Nat.factorization_div hpn, Finsupp.tsub_apply]
  by_cases hqp : q=p
  · subst q
    rw [hp.factorization_self]
    omega
  · rw [hp.factorization, Finsupp.single_apply, ite_eq_right hqp, tsub_zero]
    exact hle q

theorem ghost_edges (a : ℕ → ℤ) : Edges (ghost a) := by
  intro n p hn hp hpn
  have hn' : 0<n/p := Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos
  have hs : (n/p).divisors ⊆ n.divisors :=
    Nat.divisors_subset_of_dvd hn.ne' (Nat.div_dvd_of_dvd hpn)
  unfold ghost
  rw [← Finset.sum_sdiff hs, add_sub_cancel_right]
  apply Finset.dvd_sum
  intro d hd
  have hh := Finset.mem_sdiff.mp hd
  have hdn := (Nat.mem_divisors.mp hh.1).1
  have hnd : ¬ d∣n/p := fun h => hh.2 (Nat.mem_divisors.mpr ⟨h,hn'.ne'⟩)
  exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr
    (edge_divisor n p d hn hp hpn hdn hnd)) _

theorem integral_residue (w : ℕ → ℤ) (hw : Edges w) (a : ℕ → ℤ)
    (n : ℕ) (hn : 0<n) (hprev : ∀ k, 0<k → k<n → ghost a k = w k) :
    (n : ℤ) ∣ w n - ghost a n := by
  rw [Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  have hk := (hp.pow_dvd_iff_le_factorization hn.ne').mp hpk
  by_cases hk0 : k=0
  · simp [hk0]
  have hpdiv : p∣n := (hp.dvd_iff_one_le_factorization hn.ne').mpr (by omega)
  have hpos := Nat.div_pos (Nat.le_of_dvd hn hpdiv) hp.pos
  have hlt := Nat.div_lt_self hn hp.one_lt
  have hw' := hw n p hn hp hpdiv
  have ha := ghost_edges a n p hn hp hpdiv
  rw [hprev _ hpos hlt] at ha
  have hcomb := dvd_sub hw' ha
  have he : (w n - w (n/p)) - (ghost a n - w (n/p)) = w n - ghost a n := by ring
  rw [he, Int.natCast_dvd] at hcomb
  exact dvd_trans ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).mpr hk) hcomb

/-- A completely constructive triangular inversion, extending one coordinate at a time. -/
def approximate (w : ℕ → ℤ) : ℕ → (ℕ → ℤ)
  | 0 => 0
  | n+1 => approximate w n + delta (n+1)
      ((w (n+1) - ghost (approximate w n) (n+1)) / (n+1))

theorem approximate_prefix (w : ℕ → ℤ) (hw : Edges w) (m : ℕ) :
    ∀ n, 0<n → n≤m → ghost (approximate w m) n = w n := by
  induction m with
  | zero => intro n hn hnm; omega
  | succ m ih =>
    intro n hn hnm
    rw [approximate, ghost_add, ghost_delta _ _ _ hn]
    by_cases he : n=m+1
    · subst n
      simp only [dvd_refl, ite_true]
      have hd := integral_residue w hw (approximate w m) (m+1) (by omega)
        (fun k hk hkm => ih k hk (by omega))
      have ht := Int.ediv_mul_cancel hd
      push_cast at ht ⊢
      linarith
    · have hlt : n<m+1 := by omega
      have hnd : ¬ m+1∣n := fun hd => by have := Nat.le_of_dvd hn hd; omega
      simp [hnd, ih n hn (by omega)]

theorem approximate_stable (w : ℕ → ℤ) (m n : ℕ) (h : n≤m) :
    approximate w m n = approximate w n n := by
  induction m with
  | zero =>
    have he : n=0 := by omega
    subst n
    rfl
  | succ m ih =>
    by_cases he : n=m+1
    · subst n; rfl
    · rw [approximate, Pi.add_apply, delta, ite_eq_right he, add_zero]
      exact ih (by omega)

/-- The exact Dwork converse for these integral ghost coordinates. -/
theorem edges_iff_expansion (w : ℕ → ℤ) :
    Edges w ↔ ∃ a : ℕ → ℤ, ∀ n, 0<n → ghost a n = w n := by
  constructor
  · intro hw
    refine ⟨fun n => approximate w n n, ?_⟩
    intro n hn
    rw [← approximate_prefix w hw n n hn le_rfl]
    unfold ghost
    apply Finset.sum_congr rfl
    intro d hd
    rw [approximate_stable w n d (Nat.le_of_dvd hn (Nat.mem_divisors.mp hd).1)]
  · rintro ⟨a,ha⟩ n p hn hp hpn
    rw [← ha n hn, ← ha (n/p) (Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos)]
    exact ghost_edges a n p hn hp hpn

/-- Any positive L divisible by all positive integers through 2D is a period.
The gcd formula is stronger and proves compression to the divisor lattice. -/
theorem gcd_rigidity (D L : ℕ) (hL : 0<L)
    (hcover : ∀ d, 0<d → d≤2*D → d∣L)
    (w : ℕ → ℤ) (hw : Edges w) (hb : ∀ n, 0<n → |w n|≤(D:ℤ)) :
    ∀ n, 0<n → w n = w (n.gcd L) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hd : n∣L
    · rw [Nat.gcd_eq_left hd]
    · have hbad : ∃ p, p.Prime ∧ L.factorization p < n.factorization p := by
        by_contra! h
        exact hd ((Nat.factorization_prime_le_iff_dvd hn.ne' hL.ne').mp h)
      obtain ⟨p,hp,hbad⟩ := hbad
      have hpdiv : p∣n := (hp.dvd_iff_one_le_factorization hn.ne').mpr (by omega)
      have hpos := Nat.div_pos (Nat.le_of_dvd hn hpdiv) hp.pos
      have hlt := Nat.div_lt_self hn hp.one_lt
      have hbig : 2*D < p^n.factorization p := by
        by_contra! h
        exact (not_le_of_gt hbad) ((hp.pow_dvd_iff_le_factorization hL.ne').mp
          (hcover _ (pow_pos hp.pos _) h))
      have hsame : w n = w (n/p) :=
        unique_bounded_residue (D:ℤ) _ _ _ (by exact_mod_cast hbig)
          (hb n hn) (hb _ hpos) (hw n p hn hp hpdiv)
      have hg : (n/p).gcd L = n.gcd L := by
        have h1 : (n/p).gcd L ≠ 0 := by simp [hpos.ne']
        have h2 : n.gcd L ≠ 0 := by simp [hn.ne']
        apply (Nat.factorization_inj h1 h2)
        rw [Nat.factorization_gcd hpos.ne' hL.ne', Nat.factorization_gcd hn.ne' hL.ne',
          Nat.factorization_div hpdiv]
        ext q
        simp only [Finsupp.inf_apply, Finsupp.tsub_apply]
        by_cases hq : q=p
        · subst q
          rw [hp.factorization_self]
          omega
        · rw [hp.factorization, Finsupp.single_apply, ite_eq_right hq, tsub_zero]
      rw [hsame, ih _ hlt hpos, hg]

def universalPeriod (D : ℕ) : ℕ := (Finset.Icc 1 (2*D)).lcm id

theorem universalPeriod_pos (D : ℕ) : 0 < universalPeriod D := by
  apply Nat.pos_of_ne_zero
  intro h
  rw [universalPeriod, Finset.lcm_eq_zero_iff] at h
  simp at h

theorem divides_universalPeriod (D d : ℕ) (hd : 0<d) (hle : d≤2*D) :
    d ∣ universalPeriod D :=
  Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hd,hle⟩)

theorem periodic (D : ℕ) (w : ℕ → ℤ) (hw : Edges w)
    (hb : ∀ n, 0<n → |w n|≤(D:ℤ)) (n : ℕ) (hn : 0<n) :
    w (n+universalPeriod D) = w n := by
  let L := universalPeriod D
  have hL := universalPeriod_pos D
  have hr := gcd_rigidity D L hL (divides_universalPeriod D) w hw hb
  change w (n+L) = w n
  rw [hr _ (by omega), hr n hn, Nat.gcd_add_self_left]

end ElasticMathematics.Edges035
