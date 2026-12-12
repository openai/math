module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NDensity
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NSandwich
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NPlane

/-! # Motivated classes: identification and fixed-class criterion -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre

open SP SP.Back

variable [Kit] [AlgKit] [Groups.TensorQuiver.LocalSpan.{1}]

lemma sandwich (X : SP) (c : Rule ℚ) (hc : ∀ n, c n n ≠ 0)
    {allowed} (e : X.Enough allowed) (i : ℤ) :
    X.motivatedSpan c allowed i = Fix X i :=
  le_antisymm (motivated_fix _ e) ((Dense.density _ _).trans (N_motivated hc e))

lemma motivated_eq_fix (X : SP) (i : ℤ) : X.motivated i = Fix X i := by
  refine sandwich X _ (fun _ => one_ne_zero) ⟨fun _ _ h => h, ?_⟩ i
  intro Y f
  obtain ⟨e⟩ := emb_exists X
  obtain ⟨P,p⟩ := pol_exists (e.segre f)
  exact ⟨e,P,⟨_,p⟩,p⟩

theorem MotivatedIdentification.assemblyStep : MotivatedIdentification where
  embedding := emb_exists
  finite := finiteQ
  rank := rank_two
  plane _ _ _ _ _ _ := SP.Back.plane
  polarity _ := pol_exists
  lef _ _ _ := pol_hl
  reversal _ _ _ p c i := rev_uniq (pol_hl p) c (add_sub_cancel i _)
  trace := trace_exists
  duality := SP.Back.duality
  classes := AlgKit.classes
  algebraic_support := AlgKit.support
  algebraic_push := AlgKit.pushes
  span X c hc _ i e :=
    (sandwich X c (fun n => hc n n le_rfl) e i).trans (motivated_eq_fix X i).symm

theorem FixedCriterion.assemblyStep : FixedCriterion := by
  intro X i x
  rw [motivated_eq_fix]
  rfl

end OAI.NumberTheory.Transcendence.MixedTate.Andre
