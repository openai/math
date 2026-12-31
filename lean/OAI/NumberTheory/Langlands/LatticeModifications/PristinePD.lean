module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedOnce
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedBeacon
public import OAI.NumberTheory.Langlands.LatticeModifications.Empty
public import OAI.NumberTheory.Langlands.AG.AffineEtale
import OAI.NumberTheory.Langlands.LatticeModifications.TeichStrong
import OAI.NumberTheory.Langlands.AG.Op.IsoSlide
public import OAI.NumberTheory.Langlands.LatticeModifications.BranchGeometry
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.BranchBasic
import OAI.NumberTheory.Langlands.AG.Affine

/-! The empty-word marker has the usual étale orientation over returns. -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.uBranch
open AG Space _root_.OAI.NumberTheory.Langlands.Witt
open isoJet hiding pt lower comp_app

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E} {w : List (Step n E)}
   {a t l u : ℕ} {A B : CommAlgCat.{0} k}
  {f : pt k ⟶ marked p k σ ([] : List (Step n E))} {y : pt k ⟶ pt k}
  (r : MarkRange ([] : List (Step n E)) a t l) (hf : marked.MapsBounded f a)

open Bearing Depth
namespace Once


variable [ChowBM k] [Biv (Space k)] [Orientation k] [Good (pt k)]
    [LocalDegreeAPI k]
    [MarkerOrientation p k n E] [MarkerOrientationLaws p k n E]
    [LandmarkLaw p k n E]
    [CycleAPI k] [ChowPointAPI k] [IsAlgClosed k] [OpDetectAPI k]
    [FlatBasic k] [AffineEtaleAPI k]
    [JetOrientation p k n E] [JetOrientationLaws p k n E]
    [JetDigitIso p k n E] [JetDigitLaw p k n E]
variable [JoltAPI p k n E] [PointMarkerAPI p k n E]
    (aff : Affine (project t l f)) (et : Etale (project t l f))

attribute [local instance] prod_snd_iso

include r hf aff et in
lemma heel_marker :
    ((isoJet.orient ..).base (heel_pb ..)).thenAs (flatOp (project t l f)) (show _ = portal .. from rfl) =
      orient t l f := by
  have := teich.good p k n E l
  have hs := (JetOrientationLaws.strong l).base (heel_pb p k n σ l)
  have he := (aff.bsmooth_etale et).flat
  apply orient_compare r hf
  · simpa using! hs.degree.thenAs (FlatBasic.flatOp_degree he) rfl
  intro y d
  have := (MarkerOrientationLaws.calibrated r hf).rep (pb.isPullback _ (prod.lift y (latSpace.stdHom ..)))
  refine ⟨_,_,_, knock d,_,teich.strong ..,
    clean_etale (et.base (knock_pb d)) (he.base (knock_pb d)) _,?_,?_⟩
  · erw [Op.thenAs_base _ _ hs.rep he.rep (step_pb d) (knock_pb d) (end_pt _)]

    simp only [flatOp_base he,Op.base_base,step_clutch]
    rw [← (sock d).quill_orient]
    rfl
  · obtain ⟨b⟩ := bearing r hf d
    exact JoltAPI.clean (teich.strong ..) (𝟙 _) _ (fun _ _ _ _ => order r hf b)

variable [ChainOrientation p k n E]
include r hf aff et

lemma flat_pd :
    pd t l f (Op.unit _) = flatOp _ := by
  have s := (JetOrientationLaws.strong l).base (returnLeg.nil_pb (latSpace.F p k n 1 σ) (𝟙 _) l)
  have b := MarkerOrientationLaws.calibrated r hf
  have p := (aff.bsmooth_etale et).flat.rep
  rw [pd,returnLeg.orient_nil]
  apply s.cancel p rfl
  erw [Op.poincare_rule s b (BRep.id _)]
  erw [← heel_marker r hf aff et]
  have g := Op.retarget s.rep (shoe ..) rfl (a := (isoJet.orient ..).base (returnLeg.nil_pb ..))
  simp only [Op.base_base,Category.id_comp] at g
  erw [Op.unit,BEquiv.op_base,← g]
  exact (Op.assoc _ _ _ (.iso _) ((JetOrientationLaws.strong l).base (heel_pb ..)).rep p _ _ _ _).symm

omit r hf aff et
variable [MarkerAPI p k n E] [Pristine p k n E] [PostmarkAPI p k n E]
variable (p k n E) in
theorem pristinePD : PristinePD p k n E where
  prescribed {σ a t l} h z := by
    let s := (pb_map (f := z.mark) (g := bounded.ι ..) t l z.peg rfl).flip
    exact flat_pd h (bounded.ι_mapsBounded.comp _)
      (((PostmarkAPI.closed_peg _).affine.base s).comp (MarkerAPI.piece_branch h).finiteMap.affine)
      (((PostmarkAPI.open_peg _).etale.base s).comp (Pristine.etale h))

end Once
end OAI.NumberTheory.Langlands.LatticeModifications.uBranch

