module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.Headwind
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Twirl
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneTender

/-! # Turning rolls -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill

open Chord _root_.CategoryTheory

-- Control projection reductions
set_option backward.isDefEq.lazyProjDelta false

variable {J D ι : Type} [AddCommGroup D] {M : Machine J}

omit [AddCommGroup D] in
private theorem castSq (r : Reader M D) {x y x' y' : Sheet M.N D}
    (a : x = x') (b : y = y')
    {f : MX M x.box y.box} {f' : MX M x'.box y'.box} (w : HEq f f') :
    r.map x y f ≫ eqToHom (congrArg r.obj b) =
      eqToHom (congrArg r.obj a) ≫ r.map x' y' f' := by
  cases a; cases b; cases w
  simp

namespace Cartwheel

variable (B : Playbill M D ι)
  (g : B.edict.Gust) (h : B.edict.Bends)
  (u : Tilt B.edict.head.eff)
  (e : ∀ t, u.off t = -g.charge t)
include e

theorem plate (t : I) (v : B.seeds.Obj) (i : B.edict.Packet) :
    B.plate v (((g.pulse h).wheel.wind t).obj i).val =
      B.plate ((u.turn _ t).obj v) i.val := by
  refine Sheet.ext rfl (Entry.ext ?_ ?_ ?_)
  · exact congrArg (_ + ·) (add_zero i.val.tag.width)
  · exact congrArg (_ + ·) (add_zero i.val.tag.year)
  · let a := (B.stamp.sheet D).tag.yaw
    let c := i.val.tag.yaw
    change a + v.2 + (c + -g.charge t) = a + (v.2 + u.off t) + c
    rw [e,add_comm c, add_assoc a, ← add_assoc v.2, add_assoc a]

theorem live {t v i}
    (q : B.roll.live ((u.turn _ t).obj v) i) :
    B.roll.live v (((g.pulse h).wheel.wind t).obj i) :=
  (congrArg (fun x : Sheet M.N D => B.edict.head.Live x.tag) (plate B g h u e t v i)).mpr q

omit e in
theorem Cast_line (c : B.Cast) (v : B.seeds.Obj)
    {i j : B.edict.Packet} {f : i ⟶ j} {x}
    (m : Edict.Line f x) (a : B.roll.live v i) (b : B.roll.live v j) :
    B.roll.map v f = B.reader.map _ _ (B.packetMX v i j x) := by
  rw [m.arrow]
  exact c.map v m.go a b

theorem map (c : B.Cast) (t) (v : B.seeds.Obj)
    {i j : B.edict.Packet} (f : i ⟶ j)
    (a : B.roll.live ((u.turn _ t).obj v) i)
    (b : B.roll.live ((u.turn _ t).obj v) j) :
    B.roll.map v (((g.pulse h).wheel.wind t).map f) ≫
      eqToHom (congrArg B.reader.obj (plate B g h u e t v j)) =
    eqToHom (congrArg B.reader.obj (plate B g h u e t v i)) ≫
      B.roll.map ((u.turn _ t).obj v) f := by
  have m := Edict.Line.rep f
  have n := m.wind h.toLeans (-g.charge t)
  erw [Cast_line B c _ m a b,
    Cast_line B c v n (live B g h u e a) (live B g h u e b)]
  exact castSq _ (plate B g h u e t v i) (plate B g h u e t v j) HEq.rfl

theorem stroke (t) {v z} (f : B.seeds.edge v z) (i : B.edict.Packet) :
    B.roll.stroke f (((g.pulse h).wheel.wind t).obj i) ≫
      eqToHom (congrArg B.reader.obj (plate B g h u e t z i)) =
    eqToHom (congrArg B.reader.obj (plate B g h u e t v i)) ≫
      B.roll.stroke ((u.turn _ t).map f) i := by
  refine castSq _ (plate B g h u e t v i) (plate B g h u e t z i) ?_
  cases f <;> rfl

omit e in
private theorem edgeMX (s : Seg) (v : B.seeds.Obj) (i : B.edict.Packet) :
    B.stampMX (B.grove.mx _ (u.edge _ s v)) i.val =
      MX.id M (B.plate v i.val).box := by
  change (((Shoot.id M (B.grove.grain v.1)).mx).wl _).wr _ = _
  rw [Shoot.mx_id,MX.wl_id,MX.wr_id]
  rfl

omit e in
theorem veer_line (s : Seg) (i : B.edict.Packet) :
    Edict.Line (((g.pulse h).wheel.veer s).app i) (MX.id M i.val.box) := by
  obtain ⟨x,m,_,hx⟩ := h.toLeans.track_veer _ _ (g.effective s) i
  exact (eq_of_heq hx) ▸ m

theorem seg (c : B.Cast) (s : Seg) (v : B.seeds.Obj) (i : B.edict.Packet)
    (a : B.roll.live ((u.turn _ s.l).obj v) i)
    (b : B.roll.live ((u.turn _ s.r).obj v) i) :
    B.roll.map v (((g.pulse h).wheel.veer s).app i) ≫
      eqToHom (congrArg B.reader.obj (plate B g h u e _ v i)) =
    eqToHom (congrArg B.reader.obj (plate B g h u e _ v i)) ≫
      B.roll.stroke (u.edge _ s v) i := by
  rw [Cast_line B c v (veer_line B g h s i) (live B g h u e a) (live B g h u e b)]
  refine castSq _ (plate B g h u e s.l v i) (plate B g h u e s.r v i) ?_
  exact heq_of_eq ((MX.wl_id i.val.box (B.context v).sheet.box).trans (edgeMX B u s v i).symm)

def revolves (c : B.Cast) (e : ∀ t, u.off t = -g.charge t) :
    u.Revolves (g.pulse h).wheel B.roll where
  live := live B g h u e
  iso t v i _ := eqToIso (congrArg B.reader.obj (plate B g h u e t v i))
  map := map B g h u e c
  stroke t _ _ f i _ _ := stroke B g h u e t f i
  seg := seg B g h u e c

end Cartwheel
end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill
