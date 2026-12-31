module

public import OAI.NumberTheory.Langlands.LatticeModifications.Value
public import OAI.NumberTheory.Langlands.LatticeModifications.Till.League
public import OAI.NumberTheory.Langlands.Euler.Limit

import Mathlib.Algebra.MvPolynomial.Funext
import OAI.NumberTheory.Langlands.LatticeModifications.Register.Valid.ReadDegree
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Wages on all coefficients

The rate estimate gives summability of evaluations even in full
label directions. Thus we straightforwardly take the ultralimit
of the polynomials.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Till

open CategoryTheory _root_.Filter Topology Collapse Lab MvPolynomial
open scoped NNRat
open Euler
open scoped CoeffNorm

variable {σ : Type} {L : Lab σ} {d : Direction L} {I : Type}
    (U : UFrame I) (T : I → Till d)

abbrev notes (s : d.desk.Script) (x) := fun i X => eval x ((T i).register.read s X)

abbrev wageAt (s) (x) := Venue.pool U (grounds T) (notes T s x)

def salary (s) (X : (merger U T).C.Obj) :=
  Classical.epsilon fun p => ∀ x, eval x p = wageAt U T s x X

variable [Module ℚ≥0 d.desk.E]

structure Fleet (dim : ℕ) : Prop where
  finite : Finite σ
  ci : U.CI
  equipped : ∀ᶠ i in U.f, (T i).Equipped dim

namespace Fleet
variable {U T} {dim : ℕ} (v : Fleet U T dim) {s : d.desk.Script}
    [TillLaw]
include v

lemma league : League U T dim :=
  ⟨v.finite,v.ci,v.equipped.mono fun _ p => TillLaw.valid p⟩

lemma wage_degree (h : d.Eligible s) (a : (hall U T).bup.pre.Obj) :
    ∀ᶠ i in U.f, ((T i).register.read s (a.1 i)).totalDegree ≤ dim :=
  v.league.valid.mono fun _ p => p.register.degree_read h.sound _

variable [RateTheorem]

lemma purse (h : d.Eligible s) (x) :
    Venue.Purse U (grounds T) d.cone.base (notes T s x) where
  eventually := v.league.valid.mono fun _ p => by
    intro _ _ _ e
    rw [notes,p.register.charge_read h.sound e,map_add]
  bound := by
    have hz := d.cone.base_mem
    have hi : d.cone.Pos (im d.cone.base) := hz
    obtain ⟨m,hp,hx⟩ := hi.exists_fitsC (x + d.cone.base)
    obtain ⟨_,_,_,_,cheap⟩ := h
    obtain ⟨_,hc⟩ := cheap.reach hi
    exact ⟨_, v.equipped.mono fun i p X => by
      rw [notes, ← runeAt_nil]
      exact p.value_le (d.cone.tube_subset_ctube hz) hp.le hx hc [] (by simp) X⟩

variable [BookLaw] [Price.InitialAPI]

lemma charge_at (h : d.Eligible s) (x) :
    IsCharge (C := (merger U T).C.triCat) (wageAt U T s x) :=
  ((v.purse h x).pool v.league.crew (d.cone.tube_subset_ctube d.cone.base_mem)).isCharge

omit [Price.InitialAPI] in
lemma note_limit (h : d.Eligible s) (x) (a : (hall U T).bup.pre.Obj) :
    Tendsto (fun i => notes T s x i (a.1 i)) U.f
      (𝓝 (wageAt U T s x ((hall U T).bup.ob a))) :=
  let p := v.league.crew.stock.inPrint
  ((v.purse h x).cash.summable p).tendsto p.valid a

lemma eval_salary (h : d.Eligible s) (X x) :
    eval x (salary U T s X) = wageAt U T s x X := by
  refine Classical.epsilon_spec (p := fun p => ∀ y, eval y p = wageAt U T s y X) ?_ x
  obtain ⟨a,⟨e⟩⟩ := v.league.crew.stock.inPrint.valid.exists_rep X
  have b := v.wage_degree h a
  obtain ⟨p,t⟩ := determining_univ.has_limit b (fun y _ => ⟨_,v.note_limit h y a⟩)
  exact ⟨p, fun y =>
    (tendsto_nhds_unique (tendsto_eval b t tendsto_const_nhds) (v.note_limit h y a)).trans
      ((v.charge_at h y).iso e)⟩

lemma salary_charge (h : d.Eligible s) :
    IsCharge (C := (merger U T).C.triCat) (salary U T s) := by
  intro _ _ _ e
  apply MvPolynomial.funext
  intro x
  rw [map_add, v.eval_salary h,v.eval_salary h,v.eval_salary h,v.charge_at h x e]

lemma salary_payroll (h : d.Eligible s) (X) :
    eval 0 (salary U T s X) = payroll U T s X := v.eval_salary h _ _

lemma salary_limit (h : d.Eligible s) (a : (hall U T).bup.pre.Obj)
    {X : (merger U T).C.Obj} (e : (hall U T).bup.ob a ≅ X) :
    Tendsto (fun i => (T i).register.read s (a.1 i)) U.f (𝓝 (salary U T s X)) :=
  determining_univ.tendsto (v.wage_degree h a) fun x _ => by
    rw [v.eval_salary h, ← (v.charge_at h x).iso e]
    exact v.note_limit h x a

end Fleet
end OAI.NumberTheory.Langlands.LatticeModifications.Till
