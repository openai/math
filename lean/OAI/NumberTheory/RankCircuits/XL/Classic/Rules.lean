module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Debut
public import OAI.NumberTheory.RankCircuits.XL.Classic.Match
public import OAI.NumberTheory.RankCircuits.XL.Sys.Euler
import OAI.NumberTheory.RankCircuits.XL.Classic.Live

/-! Apply Sys.Euler to lead forms. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto
namespace Music

open Sys

namespace Lead

variable {A : Atlas} {N : ℕ} [NeZero N] {f : Music} {q : Primes}

private theorem clause [Euler] (hf : Lead A N f) (ne : f ≠ 0) (hA : A.Pervasive) (q : Primes) :
    ∃ p, ∃ V : Gal.GRep p, A.Here q V ∧ Clause V (live p f) q := by
  obtain ⟨p,hq,o,V,irr,e⟩ := hA q
  refine ⟨p,V,e q hq.symm, Euler.clause ?_ q hq.symm⟩
  refine ⟨o, irr, hf.cusp.live_center (Flagged.center hf.level),
    ⟨_, Level.good_gamma0 N, hf.cusp.live_fixed hf.level⟩,
    fun h => ne (hf.cusp.live_detect p h), ?_⟩
  filter_upwards [hf.riff,e.traces] with l t a b
  rw [← hf.cusp.live_hec, t, live_int, a, Int.cast_smul_eq_zsmul]

variable [Euler]

theorem unram (hf : Lead A N f) (ne : f ≠ 0) (hA : A.Pervasive)
    (he : N.factorization q.val = 0) :
    A.good q ∧ Hec q f = (A.trace q : ℂ) • f := by
  obtain ⟨p,V,r,c⟩ := hf.clause ne hA q
  obtain ⟨u,e⟩ := c.good fun b => (new_zero_iff ..).mp (hf.cusp.live_new (hf.fresh he) b)
  have g := r.ur.mpr u
  refine ⟨g, sub_eq_zero.mp (((hf.cusp.hec q).sub (hf.cusp.smul _)).live_detect p ?_)⟩
  rw [map_sub, sub_eq_zero]
  apply LinearMap.ext
  intro b
  rw [hf.cusp.live_hec, e, r.good g, live_int, Int.cast_smul_eq_zsmul]

theorem sign (hf : Lead A N f) (ne : f ≠ 0) (hA : A.Pervasive)
    (he : N.factorization q.val = 1) (s : ℤˣ)
    (hw : Wq q 1 • f = ((-(s : ℤ) : ℤ) : ℂ) • f) :
    ¬ A.good q ∧ A.trace q = s := by
  obtain ⟨p,V,r,c⟩ := hf.clause ne hA q
  obtain ⟨u,e⟩ := c.one (hf.cusp.live_new (hf.fresh he)) s
    (fun b => by rw [← hf.cusp.live_move, hw, live_int])
  have ql : 2 ≤ (q : ℤ) := by exact_mod_cast q.prop.two_le
  have ng : ¬ A.good q := by
    intro g
    have e' : A.trace q = s * (q + (1:ℤ)) := by
      rw [r.good g] at e
      exact_mod_cast e
    have h := A.hasse q
    rw [e', mul_pow, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one] at h
    nlinarith
  rw [r.mult ng ((r.inv.mp u).resolve_left ng), mul_comm] at e
  have e' : A.trace q * (q + (1:ℤ)) = s * (q + (1:ℤ)) := by exact_mod_cast e
  exact ⟨ng, mul_right_cancel₀ (by omega) e'⟩

theorem mult (hf : Lead A N f) (ne : f ≠ 0) (hA : A.Pervasive)
    (he : N.factorization q.val = 1) :
    ¬ A.good q ∧ A.trace q ≠ 0 ∧ Up q f = (A.trace q : ℂ) • f := by
  rw [(hf.fresh he).up_one]
  by_cases e : Wq q 1 • f = -f
  · obtain ⟨g,t⟩ := hf.sign ne hA he 1 (by simp [e])
    simp [g,t,e]
  by_cases d : Wq q 1 • f = f
  · obtain ⟨g,t⟩ := hf.sign ne hA he (-1) (by simp [d])
    simp [g,t,d]
  obtain ⟨_,t⟩ := ((hf.W he).add hf).sign
    (mt eq_neg_of_add_eq_zero_left e) hA he (-1) (by simp [smul_add, hf.W2, add_comm])
  obtain ⟨_,t'⟩ := ((hf.W he).sub hf).sign
    (sub_ne_zero.mpr d) hA he 1 (by simp [smul_sub, hf.W2]; abel)
  rw [t] at t'
  norm_num at t'

theorem ram (hf : Lead A N f) (ne : f ≠ 0) (hA : A.Pervasive)
    (he : N.factorization q.val ≠ 0) :
    ¬ A.good q ∧ (A.trace q ≠ 0 ↔ N.factorization q.val = 1) ∧
      Up q f = (A.trace q : ℂ) • f := by
  by_cases e : N.factorization q.val = 1
  · simpa [e] using hf.mult ne hA e
  have hn : 2 ≤ N.factorization q.val := by omega
  obtain ⟨p,V,r,c⟩ := hf.clause ne hA q
  have h := c.higher _ hn (hf.cusp.live_new (hf.fresh rfl))
  rw [r.inv, not_or, not_not] at h
  obtain ⟨j, hj⟩ : ∃ j, N.factorization q.val = j + 2 := ⟨_ - 2, (Nat.sub_add_cancel hn).symm⟩
  simp [h.1, h.2, e, (hf.fresh hj).up_succ_succ]

end Lead

end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
