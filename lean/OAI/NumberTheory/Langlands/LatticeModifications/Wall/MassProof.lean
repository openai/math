module

public import OAI.NumberTheory.Langlands.AG.Cancel
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ShipMass
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkerProper
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Leave
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ShipChart
import OAI.NumberTheory.Langlands.LatticeModifications.OrientationLaws
import OAI.NumberTheory.Langlands.AG.HasFrameMass.FrameFamily

/-! # Mass computation for tuple shapes from the individual ones -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space uBranch Shape

section
variable {R : Roster} (S : Shape R) (t m : ℕ∞) (x : pt R.k ⟶ S.poles)

private def call (i : R.I) : stand t m (S.polePart x i) (𝟙 _) ⟶ S.citySlot m i :=
  pb.lift (pb.fst .. ≫ project ..) (toPt _) (congrArg (· ≫ prod.snd) (pb.condition
    (portal t m (S.polePart x i)) (prod.lift (𝟙 _) (latSpace.stdHom ..))))

private lemma call_pb (i : R.I) :
    IsPullback (pb.fst ..) (call S t m x i) (project ..) (pb.fst ..) := by
  refine .of_bot ?_ rfl (pb.isPullback ..)
  have : IsIso (prod.snd : pt R.k ×ₛ latSpace R.p R.k R.n R.E ⟶ _) :=
    ⟨prod.lift (toPt _) (𝟙 _), rfl,rfl⟩
  have v : IsPullback (prod.lift (𝟙 _) (latSpace.stdHom ..)) (𝟙 _) prod.snd
      (latSpace.stdHom R.p R.k R.n R.E) := .of_vert_isIso ⟨rfl⟩
  exact (pb.isPullback (portal t m (S.polePart x i)) _).paste_vert v

private lemma call_markCity :
    (S.berths t m x ≫ pi.map (call S t m x)) ≫ S.markCity m (x ≫ prod.snd)
      = pb.snd .. := by
  apply S.seat_ext
  rw [← pb.condition]
  refine S.hall_ext (fun _ => rfl) ?_
  rw [Category.assoc (pb.fst ..), shore_snd]; rfl

end

variable (R : Roster) [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    [MarkerOrientation R.p R.k R.n R.E] [MarkerOrientationLaws R.p R.k R.n R.E]
    [JetOrientation R.p R.k R.n R.E] [JetOrientationLaws R.p R.k R.n R.E]
    [ChainOrientation R.p R.k R.n R.E] [ChainOrientationLaws R.p R.k R.n R.E]
    [ArenaLaws R] [MarkerProper R.p R.k R.n R.E] [MarkerIntegralAPI R.p R.k R.n R.E]
    [ProperCancel (Space R.k)]

theorem prove_shipMassLaw : ShipMassLaw R where
  ship S a t m r x hx := by
    let z := x ≫ prod.snd
    have c (i : R.I) : BProper (S.plainSlot i).toPt :=
      ((chain.src_proper ..).base (pb.isPullback ..)).base (pb.isPullback ..)
    have b : BProper (S.markPlain z) :=
      .of_comp ((BProper.pi_map c).base (center_pb _)) S.proper_arena.rep
    have g (i : R.I) : BProper (call S t m x i) :=
      (MarkerProper.project (r i) (hx.polePart i) (.id _)).base (call_pb ..)
    refine HasFrameMass.transport S.proper_arena (ArenaLaws.leave S m).rep
      ((BProper.iso (S.berths ..)).comp (BProper.pi_map g))
      (S.markCity_pb m z) b (call_markCity ..) ?_

    rw [leaveOrient_markCity,S.passOrient_stand r hx]
    refine HasFrameMass.family c (fun i => (S.homotopy_leaveSlot m i).rep) g
      (fun i => ?_) (S.berths_pb t m x)
    exact MarkerIntegralAPI.point (r i) (hx.polePart i) (pb.isPullback ..)
      (S.leaveSlot_pb m i) (call_pb ..) (pb.isPullback ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
