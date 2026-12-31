module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Roll.Wake
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Pencil
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Halyard

/-!
# The unary pair over Trim

Record the simultaneous chain via Gear at any smaller positive precision.
This records exactly the new middle over the old chain:
see uGear.core_isPullback. Arrows use the Gear action.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open AG Space

variable {R : Roster} (S : Shape R)

section
variable (m : ℕ∞) (i : R.I) {w : List (Step R.n R.E)}

def seatSlotMap (h : (S.profile i).word = w) :
    GD.Map (S.street m)
      (uAtlas.action R.p R.k R.σ (S.voyageRoom i h (rfl : S.throttle m = _))).gd
      (S.seat m ≫ S.slotAs m i h) := by
  subst w
  exact (S.seatMap m).trans (S.slotMap m i)

lemma seat_slot (h : (S.profile i).word = w) {l : ℕ∞} (k : S.Fits m l) :
    (S.bridgeMap k).arr ≫ (S.seatSlotMap m i h).arr = (S.voyageMap k i h rfl).arr := by
  subst w; rfl
end

namespace Rattle.Hot

variable {S} {r : S.Rattle} (z : r.Hot) {l m n : ℕ∞}
  (k : S.Fits m l) (t : S.Fits l n)

abbrev helm (km : m ≤ l) : S.trim l ⟶ z.window m :=
  S.lowerTrim km ≫ S.seat m ≫ z.chute m

abbrev helmMap (km : m ≤ l) :=
  (S.lowerTrimMap km).trans (S.seatSlotMap m z.i ((r.tip z.i).src z.h))

lemma helm_bridge :
    S.bridge t ≫ z.helm k.le = S.forget t.le ≫ z.old k := by
  rw [helm,← Category.assoc, cross_bridge k t k.le t.le, ← z.study_voyage]
  rfl

lemma helm_arr [S.Tidy] :
    (S.curbMap t).arr ≫ (z.helmMap k.le).arr = (S.key t).arr ≫ (z.oldMap k).arr := by
  let g := (S.seatSlotMap m z.i ((r.tip z.i).src z.h)).arr
  change _ ≫ (S.lowerTrimMap k.le).arr ≫ g = _
  rw [← Category.assoc, ← key_bridge t k, Category.assoc]
  exact congrArg (_ ≫ ·) (S.seat_slot ..)

lemma oar_cart : (z.oar m).Cart :=
  .of_trans (D := (uAtlas.action R.p R.k R.σ (z.roomOld m)).map)
    (uGear.action R.p R.k R.σ (z.roomOld m) (z.roomNew m)).cart (GD.Action.cart _)

variable (km : m ≤ l)

abbrev harbor := pb (z.pane m) (z.helm km)
abbrev bollard : z.harbor km ⟶ S.trim l := pb.snd ..

def signalFlag : (S.street l).Action (z.bollard km) :=
  GD.Hitch.action (z.helmMap km) z.oar_cart (pb.isPullback ..)

lemma signal_rule {A} (a : (S.street l).arr A) (x) (e) :
    GD.Hitch.Lifts (z.oar m) (z.helmMap km) (pb.fst ..) (z.bollard km) a x
      ((z.signalFlag km).act a x e) :=
  GD.Hitch.rule (z.helmMap km) z.oar_cart (pb.isPullback ..) a x e

abbrev haven := pb (z.bollard km) (S.bridge t)

section Unary
variable [Subsingleton r.Hot]

private lemma slot_pb :
    IsPullback (pi.π _ z) r.flow z.inlet (pi.π _ z) := by
  refine isPullback_of_app rfl ?_ ?_
  · intro A a b e _
    funext z'
    cases Subsingleton.elim z z'
    exact e
  · intro A a b e
    refine ⟨fun z' => Subsingleton.elim z z' ▸ a,rfl,?_⟩
    funext z'
    cases Subsingleton.elim z z'
    exact e

lemma basin_slot :
    IsPullback (pb.fst r.flow (r.streams k) ≫ pi.π _ z) (pb.snd ..) z.inlet (r.streams k ≫ pi.π _ z) :=
  (pb.isPullback ..).paste_horiz z.slot_pb

end Unary

abbrev mooring (k : S.Fits m l) (t : S.Fits l n) : z.haven t k.le ⟶ z.pier :=
  pb.fst .. ≫ pb.fst .. ≫ uGear.core ..

lemma mooring_pb :
    IsPullback (z.mooring k t) (pb.snd ..) z.inlet (S.forget t.le ≫ r.streams k ≫ pi.π _ z) := by
  rw [streams_slot, ←Category.assoc, ← z.helm_bridge]
  exact (pb.isPullback ..).paste_horiz ((pb.isPullback ..).paste_horiz (uGear.core_isPullback ..))

end Rattle.Hot
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
