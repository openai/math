module

public import OAI.NumberTheory.Langlands.PortraitResid
public import OAI.NumberTheory.Langlands.LatticeModifications.Vocal.VocalScore
public import OAI.NumberTheory.Langlands.TangentAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Beta

import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Gaussian tangent law in scalar realizations
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Vocal.Good

open CategoryTheory.Langlands Geometry.Langlands Langlands

open scoped Langlands.Ac
open Langlands.EN

attribute [local instance] BT.Flat.cat

variable [GenericKit.{0}] [BT.AptAPI.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
  {K : LabelKit} {R : KitRep K (FB C)} {G : Geo K} {V : Vocal R G}
  (h : V.Good) {A : Lab K}

include h

lemma draw_interp (x y : State G A) (t : ℝ) :
    V.draw (interp x y t) = interp (V.draw x) (V.draw y) t :=
  (h.isometry _).interp x y t

lemma gaussianStates (A : Lab K) :
    GaussianStates (Set.range (V.draw (A := A))) := by
  constructor
  · exact LForm.mass_cell.trans (h.length _)
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ _ _ _
    exact ⟨_, h.draw_interp ..⟩
  · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    rw [h.disp, (h.isometry _).dist_eq]

variable [TangentAPI.{0, 0}] [ResidueKit.{0}] [Subsingleton (Eval C)]
  {B : FB C} {o : State G A} (a : Portrait (V.draw o) B)

lemma pair_portrait (x y : State G A) :
    GaussianPair ((a.resid.log (V.draw x)).pairLaw (a.resid.log (V.draw y)))
      (dist o x ^ 2) (dist o y ^ 2)
      ((a.resid.log (V.draw x)).pair (a.resid.log (V.draw y))) := by
  rw [← (h.isometry _).dist_eq o x, ← (h.isometry _).dist_eq o y]
  exact a.resid.good.gaussianPair (h.gaussianStates _) ⟨_,rfl⟩ ⟨_,rfl⟩ ⟨_,rfl⟩

open Rates

lemma bias_portrait [VelocityKit.{0}] (x : State G A) (ξ : Tits (State G A)) :
    Bias ξ o x ((a.resid.log (V.draw x)).pair (a.resid.log (V.draw (ξ.ray o 1)))) := by
  have t := (a.resid.good.busemann (V.draw x) ((R.base A).velocity (V.score ξ))).neg
  rw [h.ray] at t
  unfold Bias beta
  simpa only [← h.draw_interp, h.velocity_busemann, neg_neg, neg_div] using t

end OAI.NumberTheory.Langlands.LatticeModifications.Vocal.Good
