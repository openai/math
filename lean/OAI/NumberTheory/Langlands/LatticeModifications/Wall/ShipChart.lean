module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.DockOrient
public import OAI.NumberTheory.Langlands.LatticeModifications.Landmark
public import OAI.NumberTheory.Langlands.AG.ChartFamily

/-! # Landmark charts on products -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space uBranch

namespace Roster
variable (R : Roster) (m : ℕ)

abbrev wheelhouse := pi (fun _ : R.I => teich R.p R.k R.n R.E m)

def wheelZero : pt R.k ⟶ R.wheelhouse m :=
  pi.lift fun _ => teich.origin ..

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

def wheelOrient : Op (R.wheelhouse m).toPt :=
  Op.tuple fun _ => teich.orient ..

end Roster
namespace Shape
variable {R : Roster} (S : Shape R)

section
variable (t m : ℕ∞) (x : pt R.k ⟶ S.poles)

def berths : S.ship t m x ⟶ pi (fun i => stand t m (S.polePart x i) (𝟙 _)) :=
  pi.lift fun i =>
    pb.lift (pb.fst .. ≫ S.portPart _ _ _ i) (toPt _)
      (congrArg (· ≫ prod.map (𝟙 _) (pi.π _ i)) (S.ship_dock ..))

lemma berths_pb :
    IsPullback (S.berths t m x) (toPt _) (pi.map fun _ => toPt _) piCenter :=
  .of_right
    ((S.ship_isPullback ..).paste_horiz (S.dock_pb t m x)) rfl
    (pi.map_pb (fun _ => pb.isPullback ..))

instance : IsIso (S.berths t m x) :=
  have : IsIso (piCenter (ι := R.I) (k := R.k)) := ⟨toPt _,rfl,rfl⟩
  (S.berths_pb t m x).isIso_fst_of_isIso

end

variable {a t m : ℕ} (r : S.PortRange a t m)
    {x : pt R.k ⟶ S.poles} (hx : S.WithinCores x a) (d : pt R.k ⟶ S.ship t m x)

def tillPoint (i : R.I) :=
  d ≫ S.berths t m x ≫ pi.π _ i

def tillPart (i : R.I) :=
  landmark (r i) (hx.polePart i) (S.tillPoint d i)

def till : R.wheelhouse m ⟶ S.ship t m x :=
  pi.map (S.tillPart r hx d) ≫ inv (S.berths t m x)

@[reassoc]
lemma till_berths :
    S.till r hx d ≫ S.berths t m x = pi.map (S.tillPart r hx d) := by simp [till]

@[reassoc]
lemma wheelZero_till : R.wheelZero m ≫ S.till r hx d = d := by
  rw [← cancel_mono (S.berths t m x), Category.assoc,till_berths]
  exact pi.hom_ext fun i => origin_landmark ..

variable [ChowBM R.k] [Biv (Space R.k)]
variable [MarkerOrientation R.p R.k R.n R.E]
variable [MarkerOrientationLaws R.p R.k R.n R.E]

include r hx in
lemma passOrient_stand :
    S.passOrient t m x =
      (Op.family fun _ => standOrient ..).base (S.berths_pb t m x) := by
  unfold passOrient dockOrient standOrient
  erw [← Op.family_base, Op.base_base, Op.base_base]
  · rfl
  · exact fun i => (MarkerOrientationLaws.calibrated (r i) (hx.polePart i)).rep

variable [Orientation R.k] [Good (pt R.k)] [LocalDegreeAPI R.k]
  [LandmarkLaw R.p R.k R.n R.E]

lemma chartAt_till [Good (teich R.p R.k R.n R.E m)] :
    ChartAt (S.till r hx d) (R.wheelZero m) (R.wheelOrient m) (S.passOrient t m x) := by
  have : ∀ i, Good (stand t m (S.polePart x i) (𝟙 _)) := fun i =>
    (MarkerOrientationLaws.calibrated (r i) (hx.polePart i)).rep (pb.isPullback ..)
  have : Good (S.ship t m x) :=
    BRep.pi_map (fun _ => .of_good _) (S.berths_pb t m x)
  have : Good (R.wheelhouse m) := good_family _
  rw [S.passOrient_stand r hx]
  exact ChartAt.family (center_pb _) (S.berths_pb ..)
    ((Category.id_comp _).trans (S.till_berths r hx d).symm) _
    (fun i => LandmarkLaw.chart (r i) (hx.polePart i) (S.tillPoint d i))

end Shape
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
