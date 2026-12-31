module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Crosswind
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Roll
import OAI.NumberTheory.Langlands.AG.PerfectionScheme

/-!
# Shaved flight square
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R) {m l : ℕ} {A : R.Alg}

variable {S}

def catches (x : S.trim m A) (d : R.knob m A) (y : S.trim m A) : Prop :=
  (S.steer m).act (Pilot.signal _ (tune d)) ((S.seat m).app y)
    ((Pilot.edge ..).1.trans y.2.symm) = (S.seat m).app x

lemma catches_inj {x y z : S.trim m A} {d : R.knob m A} (h : catches x d y)
    (g : catches x d z) : y = z := by
  let j := Pilot.signal (S.throttle m) (tune d)
  let j' := (R.taxi _).inv.app j
  have e (u) (hu : catches x d u) :
      (S.steer m).act j' ((S.seat m).app x) (by simp [j',j,(Pilot.edge ..).2]; exact x.2.symm)
      = (S.seat m).app u := by
    unfold catches at hu
    simp only [← hu]
    exact (S.steer m).inv_act
  exact Subtype.ext (Prod.ext ((e y h).symm.trans (e z g)) rfl)

variable [NeZero l] [NeZero m] (x : S.FullMat (baseAlg R.k))

def shaved (g : m ≤ l) : R.knob m ×ₛ S.crow g ⟶ S.atlas l :=
  S.perch g ≫ flight l m x l

def Catches (h : S.Fits m l) (c : R.knob m ⟶ S.trim m) : Prop :=
  ∀ (A : R.Alg) [PerfectRing A R.p] (d : R.knob m A),
    catches ((S.bridge h).app (jet l (launch x A))) d (c.app d)

lemma shaved_app (g : m ≤ l) (d : R.knob m A) (w : S.crow g A) :
    (shaved x g).app (d,w) =
      jet l (backwind (fun i => twistW R A (tune d i)) (launch x A)
        ((S.perch g).app (d,w))) := by
  rw [← S.touch_perch g d w,tune_touch,touch_perch,backwind_gust]
  rfl

lemma shaved_flash (g : m ≤ l) :
    prod.lift (toPt _ ≫ R.still m) (𝟙 _) ≫ shaved x g = flash x g := by
  apply Space.hom_ext; intro A w
  change (shaved ..).app ((R.still m).app (),_) = _
  rw [flash_app,shaved_app,tune_still]
  simp [draftFly,sail_still,← backwind_one]
  rfl

lemma shaved_square [S.Tidy] (h : S.Fits m l) (c : R.knob m ⟶ S.trim m)
    (hc : Catches x h c) :
    IsPullback (shaved x h.depth) prod.fst (S.bridge h) c := by
  apply bridge_square; intro A _ d
  refine ⟨launch x A,d,_,shaved_app x h.depth d,fun y => ⟨fun e => ?_,
    fun a => catches_inj (ride h a _) (hc _ d)⟩⟩
  have q := hc A d
  rw [← e] at q
  unfold catches at q
  exact aligned_of_ride h q

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
