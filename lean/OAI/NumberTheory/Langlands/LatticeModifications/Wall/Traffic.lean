module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Track
public import OAI.NumberTheory.Langlands.LatticeModifications.AtlasAction
public import OAI.NumberTheory.Langlands.AG.GD.Action.ActionTuple
public import OAI.NumberTheory.Langlands.AG.GD.GDRestrict
import OAI.NumberTheory.Langlands.LatticeModifications.VAlignment
public import OAI.NumberTheory.Langlands.LatticeModifications.GD
public import OAI.NumberTheory.Langlands.AG.GD.Product

/-!
# The tuple frame-change groupoid
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Roster
variable (R : Roster) {m l : ℕ∞}

abbrev turn (l : ℕ∞) := isoJet.gd R.p R.k R.n R.E l

abbrev taxi (l : ℕ∞) : GD R.bases := GD.tuple (fun _ => R.turn l)

def short (h : m ≤ l) : (R.taxi l).Map (R.taxi m) (𝟙 _) :=
  GD.tupleMap (fun _ => isoJet.lowerMap h)
end Roster

namespace Shape
variable {R : Roster} (S : Shape R) {m l : ℕ∞} {A : R.Alg}

lemma room (m : ℕ∞) (i : R.I) : uAtlas.Room (S.profile i).word m (S.throttle m) := by
  unfold uAtlas.Room throttle
  rw [add_assoc,← Nat.cast_add]
  gcongr
  have := S.length_margin i
  omega

abbrev turnAct (m : ℕ∞) (i : R.I) := uAtlas.action R.p R.k R.σ (S.room m i)

def steer (m : ℕ∞) : (R.taxi (S.throttle m)).Action (S.foot m) :=
  (GD.Action.listTuple (S.turnAct m)).rightConst S.auxiliary

abbrev traffic (m : ℕ∞) : GD (S.uTrim m) := (S.steer m).gd

abbrev street (m : ℕ∞) : GD (S.trim m) :=
  (S.traffic m).restrict (S.seat m)

def seatMap (m : ℕ∞) : (S.street m).Map (S.traffic m) (S.seat m) :=
  (S.traffic m).restrictMap (S.seat m)

lemma equivariant_slot (m : ℕ∞) (i : R.I) :
    (S.steer m).Equivariant (S.turnAct m i)
      (GD.tupleProj _ i) (S.slot m i) where
  over _ := rfl
  act _ _ _ := rfl

def slotMap (m : ℕ∞) (i : R.I) :
    (S.traffic m).Map (S.turnAct m i).gd (S.slot m i) :=
  (S.equivariant_slot m i).map

lemma equivariant_descendTrim (h : m ≤ l) :
    (S.steer l).Equivariant (S.steer m)
      (R.short (S.throttle_mono h)) (S.descendTrim h) :=
  (GD.Action.equivariant_tupleMap (fun i => uAtlas.equivariant_lower _ _ _
    (S.room l i) (S.room m i) h (S.throttle_mono h))).rightConst (𝟙 _)

def descendTrimMap (h : m ≤ l) :
    (S.traffic l).Map (S.traffic m) (S.descendTrim h) :=
  (S.equivariant_descendTrim h).map

def lowerTrimMap (h : m ≤ l) :
    (S.street l).Map (S.street m) (S.lowerTrim h) :=
  ((S.seatMap l).trans (S.descendTrimMap h)).lift _ (S.lowerTrim_seat h)

def bell (m : ℕ∞) : (S.traffic m).arr ⟶ (R.taxi (S.throttle m)).arr :=
  (S.steer m).map.arr

lemma traffic_ext {a b : (S.traffic m).arr A}
    (hs : (S.traffic m).src.app a = (S.traffic m).src.app b)
    (e : (S.bell m).app a = (S.bell m).app b) : a = b :=
  Subtype.ext (Prod.ext e hs)

lemma descendTrim_bell (h : m ≤ l) (a : (S.traffic l).arr A) :
    (S.bell m).app ((S.descendTrimMap h).arr.app a) =
      (R.short (S.throttle_mono h)).arr.app ((S.bell l).app a) := rfl

def horn (m : ℕ∞) : (S.street m).arr ⟶ (R.taxi (S.throttle m)).arr :=
  (S.seatMap m).arr ≫ S.bell m

instance : Mono (S.seat m) :=
  ⟨fun _ _ h => S.seat_ext h⟩

lemma street_ext {a b : (S.street m).arr A}
    (hs : (S.street m).src.app a = (S.street m).src.app b)
    (e : (S.horn m).app a = (S.horn m).app b) : a = b := by
  have h : a.val = b.val := S.traffic_ext (by rw [a.edge.src,b.edge.src]; exact congrArg _ hs) e
  refine GD.Restrict.Arrow.ext hs ?_ h
  have t := a.edge.tgt.symm.trans ((congrArg _ h).trans b.edge.tgt)
  exact Subtype.ext (Prod.ext t rfl)

lemma lowerTrim_horn (h : m ≤ l) (a : (S.street l).arr A) :
    (S.horn m).app ((S.lowerTrimMap h).arr.app a) =
      (R.short (S.throttle_mono h)).arr.app ((S.horn l).app a) := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
