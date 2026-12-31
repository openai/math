module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf.TraceLaw
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf.LeafPre
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Calibers

/-! Consequences of the trace law. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf

open Analysis.Langlands
open CategoryTheory FundamentalCurve.Sites FundamentalCurve.Forms

attribute [local instance low] InnerProductSpace.complexToReal

variable {k : Type} [Field k] [Points k]
variable {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
variable {U : Setup D P} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable (l : U.Leaf V) (deg : P →ₗ[ℝ] ℝ)
variable {l deg} {X : D.Test}

lemma Ready.tensor_square (r : l.Ready X) (v : V) (Y) :
    (l.tensor (PSquare.sq ℝ v)).app Y =
      (U.dec Y).tsq fun _ => Square.sq ℝ ((l.forms v).app Y) := by
  have h : PSquare.Via (PSquare.sq ℝ v) (fun _ => Square.sq ℝ v) := by
    unfold PSquare.Via
    simp [PSquare.algebraic]
  rw [r.tensor_app h]
  exact congrArg _ (funext fun _ => Square.map_sq _ v)

lemma Ready.squareLifts_iff (r : l.Ready X) (v p) :
    U.SquareLifts (l.forms v) p ↔
      ∃ d, U.ext.Global (l.label (PSquare.sq ℝ v,p)) d := by
  unfold SquareLifts
  simp_rw [← r.tensor_square v]
  rfl

variable (r : l.Ready X) (h : l.TraceLaw deg)
include r h

lemma TraceLaw.global_iff (t p) :
    (∃ d, U.ext.Global (l.label (t,p)) d) ↔ PSquare.trace t = deg p :=
  ⟨fun ⟨_,hd⟩ => h.necessary hd, fun e => ⟨_,r.globalLift (h.attain e)⟩⟩

lemma TraceLaw.calibrated : U.Calibrated l.forms deg := by
  intro v p
  rw [r.squareLifts_iff, h.global_iff r, PSquare.trace_sq]

lemma TraceLaw.pre {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (e : W →L[ℂ] V) (he : Isometry e) :
    (l.pre e).TraceLaw deg where
  injective := by
    intro t t' ht
    rw [r.pre_tensor, r.pre_tensor] at ht
    exact (PSquare.isometry_map (f := e.restrictScalars ℝ) he).injective (h.injective ht)
  attain ht := mem_pre .. |>.mpr (h.attain
    ((PSquare.trace_map_of_isometry (e.restrictScalars ℝ) he _).trans ht))
  necessary ht := by
    rw [r.pre_label] at ht
    exact (PSquare.trace_map_of_isometry (e.restrictScalars ℝ) he _).symm.trans
      (h.necessary ht)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf
