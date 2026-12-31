module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TrimOrient
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Quay
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedOrientation

/-! # Orientations and return transform for ports -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open AG Space uBranch

variable {R : Roster} (S : Shape R) {Y Z : Space R.k}

section
variable (t m : ℕ∞) (f : Y ⟶ S.poles)

abbrev polePart (f : Y ⟶ S.poles) (i : R.I) : Y ⟶ S.pole i :=
  f ≫ S.hallSlot _ i

lemma WithinCores.polePart {S : Shape R} {f : Y ⟶ S.poles} {a : ℕ}
    (h : S.WithinCores f a) (i : R.I) : marked.MapsBounded (S.polePart f i) a :=
  fun _ y => h y i

def portPart (i : R.I) : S.port t m f ⟶ over t m (S.polePart f i) :=
  pb.lift (pb.fst .. ≫ S.hallSlot _ i) (pb.snd ..)
    (congrArg (· ≫ S.hallSlot _ i) (pb.condition (S.result t m) f))

@[reassoc]
lemma portPart_project (i : R.I) :
    S.portPart t m f i ≫ project .. = S.shore t m f ≫ S.slot m i := rfl

@[reassoc]
lemma portPart_snd (i : R.I) :
    S.portPart t m f i ≫ pb.snd .. = pb.snd .. := rfl

@[reassoc]
lemma shore_snd :
    S.shore t m f ≫ prod.snd = pb.snd .. ≫ f ≫ prod.snd :=
  congrArg (· ≫ prod.snd) (pb.condition (S.result t m) f)

lemma dock_pb :
    IsPullback (pi.lift (S.portPart t m f)) (S.dock t m f)
      (pi.map fun _ => portal ..) (pi.lift fun i => prod.map (𝟙 _) (pi.π _ i)) := by
  refine .mk' rfl ?_ ?_
  · intro X x y h k
    have e : x ≫ pb.snd .. = y ≫ pb.snd .. := congrArg (· ≫ prod.fst) k
    refine pb.hom_ext (S.hall_ext (fun i => congrArg (· ≫ pi.π _ i ≫ pb.fst ..) h) ?_) e
    change x ≫ S.shore t m f ≫ prod.snd = y ≫ S.shore t m f ≫ prod.snd
    rw [shore_snd, ← Category.assoc, e, Category.assoc]
  · intro X x y h
    let v : X ⟶ S.plate t m := prod.lift (x ≫ pi.map fun _ => pb.fst ..)
      (y ≫ prod.fst ≫ f ≫ prod.snd)
    have e (i : R.I) : x ≫ pi.π _ i ≫ pb.snd .. = y ≫ prod.fst :=
      congrArg (· ≫ pi.π _ i ≫ prod.fst) h
    have w : v ≫ S.result t m = (y ≫ prod.fst) ≫ f := by
      refine S.hall_ext (fun i => ?_) rfl
      rw [← e i]
      exact congrArg ((x ≫ pi.π _ i) ≫ ·)
        (pb.condition (uBranch.result ..) (S.polePart f i))
    exact ⟨pb.lift v _ w,
      pi.hom_ext (fun i => pb.hom_ext rfl (e i).symm),
      prod.hom_ext rfl (pi.hom_ext fun i => congrArg (· ≫ pi.π _ i ≫ prod.snd) h)⟩

end

variable [ChowBM R.k] [Biv (Space R.k)]
variable [MarkerOrientation R.p R.k R.n R.E]

def dockOrient (t m : ℕ) (f : Y ⟶ S.poles) :
    Op (S.dock t m f) :=
  (Op.family fun _ => uBranch.orient ..).base (S.dock_pb ..)

def passOrient (t m : ℕ) (f : Y ⟶ S.poles) :
    Op (S.pass t m f) :=
  (S.dockOrient t m f).base (S.ship_isPullback ..)

variable [Orientation R.k] [JetOrientation R.p R.k R.n R.E]
  [ChainOrientation R.p R.k R.n R.E]

def shorePD (t m : ℕ) (f : Y ⟶ S.poles) :
    Op Y.toPt →ₗ[ℚ] Op (S.shore t m f) :=
  Op.poincare (S.footOrient m) (S.dockOrient t m f)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space Shape

variable (R : Roster) [ChowBM R.k] [Biv (Space R.k)]
variable [MarkerOrientation R.p R.k R.n R.E]

class DockOrientLaws : Prop where
  calibrated (S : Shape R) {a t m : ℕ} (r : S.PortRange a t m)
    {Y : Space R.k} {f : Y ⟶ S.poles} (hf : S.WithinCores f a) :
    (S.dockOrient t m f).Calibrated (-R.jetDimens m : ℤ)
  base (S : Shape R) {a t m : ℕ} (r : S.PortRange a t m)
    {Y Z : Space R.k} {f : Y ⟶ S.poles} {g : Z ⟶ S.poles} (hf : S.WithinCores f a)
    (j : Z ⟶ Y) (e : j ≫ f = g) :
    (S.dockOrient t m f).base (S.portBase_dock_pb _ _ j e) = S.dockOrient t m g

variable {R} [DockOrientLaws R] (S : Shape R) {a t m : ℕ} (r : S.PortRange a t m)
    {Y : Space R.k} {f : Y ⟶ S.poles} (hf : S.WithinCores f a)
include r hf

lemma Shape.strong_passOrient :
    (S.passOrient t m f).Strong (-R.jetDimens m : ℤ) :=
  (DockOrientLaws.calibrated S r hf).toStrong.base _

variable [Orientation R.k] [JetOrientation R.p R.k R.n R.E]
  [ChainOrientation R.p R.k R.n R.E] [TrimOrientLaws R]
  (y : BRep Y.toPt)
include y

lemma Shape.shorePD_rule (x : Op Y.toPt) :
    (S.footOrient m).thenAs (S.shorePD t m f x) rfl =
      (x.base (prod.isPullback ..)).thenAs (S.dockOrient t m f) rfl :=
  Op.poincare_rule (TrimOrientLaws.foot ..) (DockOrientLaws.calibrated S r hf) y x

lemma Shape.gradedIso_shorePD :
    Op.GradedIso (S.shorePD t m f) S.dim := by
  rw [show (S.dim : ℤ) = -R.jetDimens m - (-(S.dim : ℤ) - R.jetDimens m) by omega]
  exact Op.gradedIso_poincare (TrimOrientLaws.foot ..) (DockOrientLaws.calibrated S r hf) y

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
