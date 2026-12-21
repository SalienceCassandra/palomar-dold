module

public import ElasticMathematics.Edges035

@[expose] public section


namespace ElasticMathematics.FiniteEdges035
open Checkpoint035 Edges035

def EdgesUpTo (m : ℕ) (w : ℕ → ℤ) : Prop :=
  ∀ n p : ℕ, 0<n → n≤m → p.Prime → p∣n →
    ((p ^ n.factorization p : ℕ) : ℤ) ∣ w n - w (n/p)

theorem local_residue (w : ℕ → ℤ) (a : ℕ → ℤ)
    (n : ℕ) (hn : 0<n)
    (hw : ∀ p, p.Prime → p∣n → ((p ^ n.factorization p : ℕ) : ℤ) ∣ w n - w (n/p)) (hprev : ∀ k, 0<k → k<n → ghost a k = w k) :
    (n : ℤ) ∣ w n - ghost a n := by
  rw [Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  have hk := (hp.pow_dvd_iff_le_factorization hn.ne').mp hpk
  by_cases hk0 : k=0
  · simp [hk0]
  have hpdiv : p∣n := (hp.dvd_iff_one_le_factorization hn.ne').mpr (by omega)
  have hpos := Nat.div_pos (Nat.le_of_dvd hn hpdiv) hp.pos
  have hlt := Nat.div_lt_self hn hp.one_lt
  have hw' := hw p hp hpdiv
  have ha := ghost_edges a n p hn hp hpdiv
  rw [hprev _ hpos hlt] at ha
  have hcomb := dvd_sub hw' ha
  have he : (w n - w (n/p)) - (ghost a n - w (n/p)) = w n - ghost a n := by ring
  rw [he, Int.natCast_dvd] at hcomb
  exact dvd_trans ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).mpr hk) hcomb

theorem finite_prefix (w : ℕ → ℤ) (m : ℕ) (hw : EdgesUpTo m w) :
    ∀ n, 0<n → n≤m → ghost (approximate w m) n = w n := by
  induction m with
  | zero => intro n hn hnm; omega
  | succ m ih =>
    have hp : EdgesUpTo m w := fun n p hn hle hp hd => hw n p hn (by omega) hp hd
    intro n hn hnm
    rw [approximate, ghost_add, ghost_delta _ _ _ hn]
    by_cases he : n=m+1
    · subst n
      simp only [dvd_refl, ite_true]
      have hd := local_residue w (approximate w m) (m+1) (by omega) (fun p hp' hd => hw _ p (by omega) le_rfl hp' hd)
        (fun k hk hkm => ih hp k hk (by omega))
      have ht := Int.ediv_mul_cancel hd
      push_cast at ht ⊢
      linarith
    · have hlt : n<m+1 := by omega
      have hnd : ¬ m+1∣n := fun hd => by have := Nat.le_of_dvd hn hd; omega
      simp [hnd, ih hp n hn (by omega)]


theorem finite_edges_iff_expansion (m : ℕ) (w : ℕ → ℤ) :
    EdgesUpTo m w ↔ ∃ a : ℕ → ℤ, ∀ n, 0<n → n≤m → ghost a n=w n := by
  constructor
  · intro hw
    exact ⟨approximate w m, finite_prefix w m hw⟩
  · rintro ⟨a,ha⟩ n p hn hnm hp hd
    have hpos := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
    have hle := Nat.div_le_self n p
    rw [← ha n hn hnm, ← ha (n/p) hpos (hle.trans hnm)]
    exact ghost_edges a n p hn hp hd

theorem finite_gcd_rigidity (D L m : ℕ) (hL : 0<L)
    (hcover : ∀ d, 0<d → d≤2*D → d∣L)
    (w : ℕ → ℤ) (hw : EdgesUpTo m w) (hb : ∀ n, 0<n → n≤m → |w n|≤(D:ℤ)) :
    ∀ n, 0<n → n≤m → w n = w (n.gcd L) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn hnm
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
          (hb n hn hnm) (hb _ hpos (by omega)) (hw n p hn hnm hp hpdiv)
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
      rw [hsame, ih _ hlt hpos (by omega), hg]

end ElasticMathematics.FiniteEdges035
