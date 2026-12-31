module

import Mathlib.Topology.Algebra.MvPolynomial

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Cashier
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Perspective
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Level
import OAI.NumberTheory.Langlands.PairSamples
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabOps

/-!
# Single-seat price by Hilbert value
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

open Salaire

variable {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight}
  {U : UFrame I} {m : f.records I} {F : Face}
variable {O : Objective (f.years I) U F m} {g : Focus O}

lemma Focus.euler_gen (g : Focus O) (p x) (h : O.fol.roll.live x p) :
    g.euler p (O.gen.obj x) = len _ (g.Γ p (O.gen.obj x)) := by
  have u := g.sure p x h
  have z := g.ready.tails.zeroth
  have a : Above (g.Γ p) 0 (O.gen.obj x) := (z.ge_pre (g.exact p)).mpr u.1
  have b : Below (g.Γ p) 0 (O.gen.obj x) := (z.low_pre (g.exact p)).mpr u.2
  unfold Focus.euler
  rw [finsum_eq_single _ 0, zpow_zero, one_mul, obs_zero]
  · rfl
  intro j hj
  apply mul_eq_zero_of_right
  apply (len_faithful _).eq_zero.mpr
  rcases lt_or_gt_of_ne hj with n|n
  · exact b _ (by exact_mod_cast neg_pos.mpr n)
  · exact a _ (by exact_mod_cast neg_lt_zero.mpr n)

open Lab

def Objective.stickerPrice (O : Objective (f.years I) U F m) (x : Qty) (b : O.D) : ℝ :=
  (MvPolynomial.eval (rc (qr (O.head.label x b))) (O.venue.P.χ O.seed)).re

lemma Cashier.price (x : Cashier g) (v : Perspective g) {a : O.Scope} (i : a.Eye) :
    O.stickerPrice i.w i.fee = len _ (x.actor.roll.obj O.root i.p) := by
  have e : O.stickerPrice i.w i.fee = (g.euler i.p O.seed : ℂ).re :=
    congrArg Complex.re (v.charge i O.seed)
  erw [e, Complex.ofReal_re, g.euler_gen _ _ i.live]
  exact (len _).iso (g.ready.snap _ _ i.live)

omit [Db.Law] in
lemma Objective.stickerPrice_continuous (O : Objective (f.years I) U F m)
    [TopologicalSpace O.D] (h : Continuous (Function.uncurry O.head.label)) :
    Continuous (Function.uncurry O.stickerPrice) :=
  Complex.continuous_re.comp ((MvPolynomial.continuous_eval (O.venue.P.χ O.seed)).comp
    (continuous_rc.comp (continuous_qr.comp h)))

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
