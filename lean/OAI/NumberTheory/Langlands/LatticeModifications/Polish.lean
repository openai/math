module

public import OAI.NumberTheory.Langlands.LatticeModifications.Finery
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedBeacon
public import OAI.NumberTheory.Langlands.LatticeModifications.StampGeo
public import OAI.NumberTheory.Langlands.AG.AffineEtale
public import OAI.NumberTheory.Langlands.LatticeModifications.TeichStrong
import OAI.NumberTheory.Langlands.AG.Affine

/-! Calibration of stamped refinements. -/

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


variable {g : X ⟶ marked p k σ w} {a' : ℕ} (r' : MarkRange w a' u l) (hg : marked.MapsBounded g a')
    {i : over t l f ⟶ over u l g}

def onStand (e : i ≫ portal .. = portal ..) (y : pt k ⟶ X) :
    stand t l f y ⟶ stand u l g y :=
  pb.lift (pb.fst .. ≫ i) (toPt _) (by rw [Category.assoc,e]; exact (pb.isPullback ..).w)

omit [Finite E] in
lemma onStand_pb (e : i ≫ portal .. = portal ..) (y : pt k ⟶ X) :
    IsPullback (pb.fst ..) (onStand e y) i (pb.fst ..) :=
  .of_bot (by rw [e]; exact pb.isPullback ..) rfl (pb.isPullback ..)

-- landmark equation direct
lemma onStand_landmark (e : i ≫ portal .. = portal ..)
    (d : pt k ⟶ stand t l f y)
    (move_i : ∀ {A : CommAlgCat.{0} k} (j : isoJet p k n E ⊤ A)
      (z : over t l f A) (h h'), i.app (move r hf le_top j z h) =
        move r' hg le_top j (i.app z) h') :
    landmark r hf d ≫ onStand e y = landmark r' hg (d ≫ onStand e y) :=
  Space.hom_ext fun _ _ => Subtype.ext (Prod.ext (move_i ..) rfl)


variable [ChowBM k] [Biv (Space k)] [Orientation k] [Good (pt k)]
    [LocalDegreeAPI k]
    [MarkerOrientation p k n E] [MarkerOrientationLaws p k n E]
    [LandmarkLaw p k n E]
    [CycleAPI k] [ChowPointAPI k] [IsAlgClosed k] [OpDetectAPI k]
    [FlatBasic k] [AffineEtaleAPI k]
    [JetOrientation p k n E] [JetOrientationLaws p k n E]
    [JetDigitIso p k n E] [JetDigitLaw p k n E]

lemma polish (p0 : i ≫ project .. = project ..) (s : i ≫ pb.snd .. = pb.snd ..)
    (fin : FiniteMap i) (et : Etale i)
    (move_i : ∀ {A : CommAlgCat.{0} k} (j : isoJet p k n E ⊤ A)
      (z : over t l f A) (h h'), i.app (move r hf le_top j z h) =
        move r' hg le_top j (i.app z) h') : Polish i := by
  have e : i ≫ portal .. = portal .. :=
    prod.hom_ext (by rw [Category.assoc,portal_fst,s,portal_fst])
      (by rw [Category.assoc,portal_snd, ← Category.assoc,p0,portal_snd])
  refine ⟨p0,s,e,fin,et,?_⟩
  have := teich.good p k n E l
  have a' := MarkerOrientationLaws.calibrated r' hg
  have hi := (fin.affine.bsmooth_etale et).flat
  apply orient_compare r hf
  · simpa using a'.degree.thenAs (FlatBasic.flatOp_degree hi) e
  intro y d
  have b := a'.toStrong.base (pb.isPullback _ (prod.lift y (latSpace.stdHom ..)))
  have := b.rep (.id_horiz _)
  have bp := onStand_pb e y
  have := hi.rep bp
  refine ⟨_, _, _, _, _, b, clean_etale (et.base bp) (hi.base bp) _, ?_, ?_⟩
  · erw [Op.thenAs_base _ _ a'.rep hi.rep (pb.isPullback ..) bp (end_pt _),flatOp_base hi]
    rfl
  · rw [onStand_landmark r hf r' hg e d move_i]
    exact LandmarkLaw.chart ..


variable [MarkerAPI p k n E] [EtaleSourceAPI k]
variable (p k n E) in
theorem refinery : Refinery p k n E where
  lower hf r r' h := by
    obtain ⟨fin,et,_⟩ := MarkerAPI.refine hf r r' h
    refine polish r hf r' hf ?_ rfl fin et ?_
    · rw [lowerOver_project,returnLeg.lower_refl,Category.comp_id]
    · intro A j z h₁ h₂
      have v := lowerOver_move r hf le_top j z h₁ r' le_top h le_rfl le_rfl
      simp only [isoJet.lower_refl,id_app] at v
      exact v h₂
  stamp r hf cf r' hg cg s e := by
    refine polish r hf r' hg rfl rfl (stampOver_branch r hf cf r' hg cg s e).finiteMap
      (stamp_etale r hf cf r' hg cg s e) ?_
    intro A j z h₁ h₂
    have H := stampOver_equivariant s e r hf r' hg le_top

    exact H.act ⟨(j,_),h₁⟩ z rfl

end OAI.NumberTheory.Langlands.LatticeModifications.uBranch
