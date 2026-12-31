module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedSocket
public import OAI.NumberTheory.Langlands.LatticeModifications.LoftLaw
public import OAI.NumberTheory.Langlands.AG.ChartAt.ChartTower

/-! Lift a landmark to the stable space; the test becomes an
endomorphism of an affine chart. -/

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

namespace Bearing

variable {d : pt k ⟶ stand t l f y} (b : Bearing d)


variable (s : (l : ℕ∞) + a + a ≤ u) (e : (t : ℕ∞) ≤ u)

variable (d) in
abbrev rim := pb (isoJet.lower e) (dive r hf d ≫ tagKey ..)

variable (d) in
def kick : rim r hf d e ⟶ loft l f e :=
  pb.lift (pb.fst ..) (pb.snd .. ≫ dive r hf d)
    ((pb.isPullback ..).w.trans (Category.assoc ..).symm)

variable (d) in
lemma kick_pb : IsPullback (kick r hf d e) (pb.snd ..) (pb.snd ..) (dive r hf d) :=
  .of_right (pb.isPullback ..) rfl (pb.isPullback ..)


variable [JetDigitIso p k n E]

def rest : rim r hf d e ⟶ loft l f e :=
  (loft_pb r hf s e).lift (pb.fst ..) (pb.snd .. ≫ b.socket)
    (by rw [Category.assoc _ b.socket,b.socket_sill]; exact (pb.isPullback ..).w)

@[reassoc] lemma rest_fst : b.rest r hf s e ≫ pb.fst .. = pb.fst .. :=
  (loft_pb ..).lift_fst ..

lemma rest_pb : IsPullback (b.rest r hf s e) (pb.snd ..) (pane r hf s e) b.socket :=
  .of_right (by rw [rest_fst,b.socket_sill]; exact pb.isPullback ..)
    ((loft_pb ..).lift_snd ..) (loft_pb ..)


lemma rest_total :
    IsPullback (b.rest r hf s e) (toPt _) (pb.snd .. ≫ portal ..)
      (prod.lift y (latSpace.stdHom ..)) :=
  (rest_pb ..).paste_vert b.socket_pb

def rimOver : rim r hf d e ⟶ stand t l f y :=
  pb.lift (b.rest r hf s e ≫ pb.snd ..) (toPt _)
    ((Category.assoc ..).trans (rest_total ..).w)

lemma rimOver_pb : IsPullback (b.rest r hf s e) (b.rimOver r hf s e)
    (pb.snd ..) (pb.fst ..) :=
  .of_bot (rest_total ..) rfl (pb.isPullback ..)

/-- Compare the two coordinates on the stabilized fiber. -/
def jolt : rim r hf d e ⟶ rim r hf d e :=
  (rimOver_pb r hf b s e).lift (kick ..) (pb.snd .. ≫ landmark r hf d) rfl

@[reassoc] lemma jolt_rest : b.jolt r hf s e ≫ b.rest r hf s e = kick .. :=
  (rimOver_pb ..).lift_fst ..

lemma jolt_pb : IsPullback (b.jolt r hf s e) (pb.snd ..) (b.rimOver r hf s e)
    (landmark r hf d) :=
  .of_right (by rw [jolt_rest]; exact kick_pb ..)
    ((rimOver_pb ..).lift_snd ..) (rimOver_pb ..)

lemma jolt_fst : b.jolt r hf s e ≫ pb.fst .. = pb.fst .. :=
  (congrArg (fun z => b.jolt r hf s e ≫ z) (rest_fst r hf b s e).symm).trans
    (jolt_rest_assoc ..)

lemma jolt_snd : b.jolt r hf s e ≫ pb.snd .. ≫ b.pen.quill = kick .. ≫ beam r hf s e := by
  rw [← socket_jet,← (rest_pb r hf b s e).w_assoc,jolt_rest_assoc,pane_jet]


variable [ChowBM k] [Biv (Space k)] [Orientation k] [JetOrientation p k n E]

variable (d) in
def rimOrient : Op (rim r hf d e).toPt :=
  (teich.orient ..).thenAs ((isoJet.orientLower ..).base (pb.isPullback ..)) rfl

variable [JetOrientationLaws p k n E] [JetDigitLaw p k n E]

include b
lemma rimOrient_strong : (rimOrient r hf d e).Strong
    (-jetDim n E l + (jetDim n E t - jetDim n E u) : ℤ) := by
  unfold rimOrient
  rw [← b.pen.quill_orient]
  exact ((JetOrientationLaws.strong _).base _).thenAs
    ((JetOrientationLaws.lower _).base _) _

lemma roof_base :
    (roof r hf s e).base (rest_total r hf b s e) = rimOrient r hf d e := by
  rw [roof,Op.thenAs_base _ _
    (((JetOrientationLaws.strong _).base (isoBundle.isPullback ..)).rep)
    ((JetOrientationLaws.lower _).base (loft_pb ..)).rep b.socket_pb (rest_pb ..) (end_pt _)]
  simp only [rafter,socket_orient,Op.base_base,rest_fst,socket_sill]
  rfl

variable [MarkerOrientation p k n E] [JetHomotopy p k n E]

lemma base_orient (hr : BRep (portal t l f))
    (h : orient t l f = floor r hf s e) :
    (standOrient t l f y).thenAs ((joist ..).base (rimOver_pb r hf b s e)) rfl =
      rimOrient r hf d e := by
  rw [standOrient,h,← roof_base r hf b s,← floor_rule _ _ _ _ hr]
  symm
  exact Op.thenAs_base _ _ hr ((JetOrientationLaws.lower _).base (pb.isPullback ..)).rep
      (pb.isPullback ..) (rimOver_pb ..) rfl _

variable [MarkerOrientationLaws p k n E] [Good (pt k)] [LocalDegreeAPI k]

lemma chart_jolt
    (h : orient t l f = floor r hf s e)
    (p₀ : pt k ⟶ rim r hf d e) :
    ChartAt (landmark r hf d) (p₀ ≫ pb.snd ..)
        (teich.orient ..) (standOrient t l f y) ↔
    ChartAt (b.jolt r hf s e) p₀ (rimOrient ..) (rimOrient ..) := by
  have hb := (MarkerOrientationLaws.calibrated r hf).toStrong
  have hj := (joist_homotopy (f := f) (l := l) e (Nat.cast_pos.mp r.pos)).toStrong
  have hb' : (standOrient t l f y).Strong _ := hb.base (pb.isPullback ..)
  have := hb.rep (pb.isPullback _ (prod.lift y (latSpace.stdHom ..)))
  have := ((JetOrientationLaws.strong _).base b.pen.quill_pb).rep (IsPullback.id_horiz _)
  have := hj.rep (b.rimOver_pb r hf s e)
  erw [← ChartAt.base_iff (jolt_pb ..).flip hb' (hj.base (b.rimOver_pb r hf s e)),
    base_orient _ _ b _ _ hb.rep h]
  simp only [joist,Op.base_base,← Category.assoc,jolt_rest]
  rfl

end Bearing
end OAI.NumberTheory.Langlands.LatticeModifications.uBranch
