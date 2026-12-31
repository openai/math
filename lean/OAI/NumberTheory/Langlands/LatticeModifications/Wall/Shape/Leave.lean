module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TrimArena
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedIntegral
public import OAI.NumberTheory.Langlands.LatticeModifications.ReturnStrong

/-! # Slot presentation of the arena -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open AG Space

variable {R : Roster} (S : Shape R)

section
variable (m : ℕ∞)

abbrev plainSlot (i : R.I) :=
  pb (pb.snd .. : S.arenaSlot i ⟶ _) (latSpace.stdHom ..)

abbrev citySlot (i : R.I) :=
  pb (returnLeg.base .. : S.ret m i ⟶ _) (latSpace.stdHom ..)

abbrev dropSlot (i : R.I) : S.ret m i ⟶ S.arenaSlot i :=
  returnLeg.drop ..

def leaveSlot (i : R.I) : S.citySlot m i ⟶ S.plainSlot i :=
  pb.lift (pb.fst .. ≫ S.dropSlot m i) (toPt _)
    ((Category.assoc ..).trans (pb.condition ..))

lemma leaveSlot_pb (i : R.I) :
    IsPullback (pb.fst ..) (S.leaveSlot m i) (S.dropSlot m i) (pb.fst ..) :=
  .of_bot (pb.isPullback ..) rfl (pb.isPullback ..)

def plain : S.arena ⟶ pi (S.plainSlot) :=
  pi.lift fun i => pb.lift (pb.fst .. ≫ S.hallSlot _ i) (toPt _)
    (congrArg (· ≫ pi.π _ i) (pb.condition S.footing R.standard))

def city : S.trim m ⟶ pi (S.citySlot m) :=
  pi.lift fun i => pb.lift (S.seat m ≫ S.slot _ i) (toPt _)
    (congrArg (· ≫ pi.π _ i) (S.seat_foot m))

lemma city_pb :
    IsPullback (S.city m) (S.leave m) (pi.map (S.leaveSlot m)) (S.plain) :=
  .of_right ((S.pb_leave m).paste_horiz (prod.map_fst_pb (pi.map (S.dropSlot m)) _))
    rfl (pi.map_pb (S.leaveSlot_pb m))

variable (x : pt R.k ⟶ S.auxiliary)

def markPlain : pi S.plainSlot ⟶ S.arena :=
  pb.lift (prod.lift (pi.map fun _ => pb.fst ..) (toPt _ ≫ x)) (toPt _)
    (pi.hom_ext fun i => congrArg (pi.π S.plainSlot i ≫ ·) (pb.condition ..))

def markCity : pi (S.citySlot m) ⟶ S.trim m :=
  pb.lift (prod.lift (pi.map fun _ => pb.fst ..) (toPt _ ≫ x)) (toPt _)
    (pi.hom_ext fun i => congrArg (pi.π (S.citySlot m) i ≫ ·) (pb.condition ..))

@[reassoc]
lemma markPlain_plain : S.markPlain x ≫ S.plain = 𝟙 _ := rfl

@[reassoc]
lemma markCity_city : S.markCity m x ≫ S.city m = 𝟙 _ := rfl

lemma markCity_pb :
    IsPullback (S.markCity m x) (pi.map (S.leaveSlot m)) (S.leave m) (S.markPlain x) :=
  .of_right (by rw [markPlain_plain, markCity_city]; exact .id_horiz _) rfl (S.city_pb m)

end

variable (m : ℕ)
variable [BM (Space R.k)] [Biv (Space R.k)] [JetOrientation R.p R.k R.n R.E]

def leaveSlotOrient (i : R.I) : Op (S.leaveSlot m i) :=
  (returnLeg.orientDrop ..).base (S.leaveSlot_pb _ i)

variable [JetOrientationLaws R.p R.k R.n R.E]

set_option backward.isDefEq.respectTransparency.types false in
lemma leaveOrient_eq :
    S.leaveOrient m = (Op.family (S.leaveSlotOrient m)).base (S.city_pb m) := by
  unfold leaveOrient retreatOrient leaveSlotOrient
  rw [← Op.family_base, Op.base_base, Op.base_base]
  · rfl
  · exact fun _ => (returnLeg.strong_orientDrop ..).rep

lemma leaveOrient_markCity (x : pt R.k ⟶ S.auxiliary) :
    (S.leaveOrient m).base (S.markCity_pb m x) = Op.family (S.leaveSlotOrient m) := by
  rw [leaveOrient_eq,Op.base_base]
  exact Op.base_id _

variable [MarkerOrientation R.p R.k R.n R.E] [MarkerIntegralAPI R.p R.k R.n R.E]

lemma homotopy_leaveSlot (i : R.I) :
    (S.leaveSlotOrient m i).Homotopy (-jetDim R.n R.E m : ℤ) :=
  ⟨(returnLeg.strong_orientDrop ..).base _,
    MarkerIntegralAPI.clutch _ _ _ (pb.isPullback ..) (S.leaveSlot_pb _ i)⟩

lemma homotopy_leave :
    (S.leaveOrient m).Homotopy (-R.jetDimens m : ℤ) := by
  rw [leaveOrient_eq, Roster.jetDimens,Nat.cast_sum, ← Finset.sum_neg_distrib]
  exact (Op.Homotopy.family (S.homotopy_leaveSlot m)).base _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
