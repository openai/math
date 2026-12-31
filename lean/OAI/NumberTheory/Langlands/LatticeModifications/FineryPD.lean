module

public import OAI.NumberTheory.Langlands.LatticeModifications.Finery
public import OAI.NumberTheory.Langlands.LatticeModifications.OrientationLaws
public import OAI.NumberTheory.Langlands.AG.AffineEtale
public import OAI.NumberTheory.Langlands.AG.ChowFlat
import OAI.NumberTheory.Langlands.LatticeModifications.ReturnStrong
import OAI.NumberTheory.Langlands.AG.Op.Pad
import OAI.NumberTheory.Langlands.AG.Affine

/-! Transition rules for PD. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.uBranch
open AG Space _root_.OAI.NumberTheory.Langlands.Witt
open isoJet hiding pt lower comp_app

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E} {w : List (Step n E)}
  {X : Space k} {a t l u : ℕ} {A B : CommAlgCat.{0} k}
  {f : X ⟶ marked p k σ w} {y : pt k ⟶ X}
  (r : MarkRange w a t l) (hf : marked.MapsBounded f a)

variable [ChowBM k] [Biv (Space k)]
    [ChainOrientation p k n E] [JetOrientation p k n E] [MarkerOrientation p k n E]
    [ChainOrientationLaws p k n E] [JetOrientationLaws p k n E] [MarkerOrientationLaws p k n E]

include r hf

omit [Finite E] in
lemma pd_rule (hx : BRep X.toPt) (x : Op X.toPt) :
    (returnLeg.orient ..).thenAs (pd t l f x) rfl =
      (x.base (prod.isPullback ..)).thenAs (orient t l f) rfl :=
  Op.poincare_rule (returnLeg.strong_orient ..) (MarkerOrientationLaws.calibrated r hf) hx x

omit [Finite E] in
lemma project_rep (hx : BRep X.toPt) : BRep (project t l f) :=
  Op.poincare_rep (returnLeg.strong_orient ..) (MarkerOrientationLaws.calibrated r hf) hx

omit [Finite E] in
lemma pd_pad {Z : Space k} {i : Z ⟶ over t l f}
    (hx : BRep X.toPt) (x : Op X.toPt) (hi : BRep i) (c : Op i)
    {j : Z ⟶ uAtlas p k σ w l} {b : Z ⟶ X ×ₛ latSpace p k n E} {z : Z ⟶ latSpace p k n E}
    (hj : i ≫ project .. = j) (hb : i ≫ portal .. = b)
    (jz : j ≫ returnLeg.base .. = z) (bz : b ≫ prod.snd = z) :
    (returnLeg.orient ..).thenAs ((pd t l f x).thenAs c hj) jz =
      (x.base (prod.isPullback ..)).thenAs ((orient t l f).thenAs c hb) bz :=
  Op.pad (pd_rule r hf hx x) (returnLeg.strong_orient ..).rep (project_rep r hf hx)
    (hx.base (prod.isPullback ..)) (MarkerOrientationLaws.calibrated r hf).rep hi _ .. 

variable [Orientation k]

omit [Finite E] in
lemma polish_pd [FlatBasic k] [AffineEtaleAPI k] {b : ℕ} {g : X ⟶ marked p k σ w}
    (r' : MarkRange w b u l) (hg : marked.MapsBounded g b)
    (hx : BRep X.toPt) {i : over u l g ⟶ over t l f}
    (s : Polish i) (x : Op X.toPt) :
    (pd t l f x).thenAs (flatOp i) s.project = pd u l g x := by
  apply (returnLeg.strong_orient ..).cancel (project_rep r' hg hx) rfl
  have hi := (s.finite.affine.bsmooth_etale s.etale).rep
  rw [pd_pad r hf hx x hi _ _ s.portal rfl rfl,s.orient, pd_rule r' hg hx x]
  rfl



variable [MarkerAPI p k n E] [RiseLaw p k n E]

omit [Finite E] [Orientation k] in
lemma rise_pd (hx : BRep X.toPt) (e : (l : ℕ∞) ≤ u) (x : Op X.toPt) :
    (pd t l f x).base (MarkerAPI.atlas_cart hf r e).flip = pd t u f x := by
  apply (returnLeg.strong_orient ..).cancel (project_rep (r.increase e) hf hx) rfl
  rw [pd_rule (r.increase e) hf hx, ← returnLeg.orient_comp _ _ _ _ e]
  have hl := (returnLeg.strong_orientLower w _ (latSpace.F p k n 1 σ) (𝟙 _) e).rep
  have b := MarkerAPI.atlas_cart hf r e
  erw [Op.slide _ _ _ (returnLeg.strong_orient ..).rep (project_rep r hf hx) hl b.flip
        _ (lowerOver_project ..) rfl _,
      pd_pad r hf hx x (hl.base b) _ _ (lowerOver_portal ..) _ rfl, RiseLaw.orient r hf e]
end OAI.NumberTheory.Langlands.LatticeModifications.uBranch
