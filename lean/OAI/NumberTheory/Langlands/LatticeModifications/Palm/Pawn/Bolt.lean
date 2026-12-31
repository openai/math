module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn.Watch
public import OAI.NumberTheory.Langlands.Sq.SqBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Keel.Weave

/-!
# Tacking the staggered roll

Packages each active cell as interval readings from the common
tide, to realize the hinge tacking. We see this tacking through
a fully faithful functor (into air-space fog).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn

open Supply Emission PIT XP Keel Lab DG Probe Teller _root_.Filter
open scoped Ac Topology

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
  {b : x.Buttons} {n : ℕ → ℕ} (P : Pawn x U F m p)

variable [Serre.Available.{0}]

open _root_.CategoryTheory

def sun : P.flatHeart.C ⥤ P.sea.world where
  obj := light P.V P.lamp.ink
  map := (light P.V P.lamp.ink).map
  map_id X := AF.map_aid _ X
  map_comp := AF.map_seq _

def sun_ff : P.sun.FullyFaithful := by
  let s := light_sat P.V P.lamp.ink
  letI : P.sun.Full := ⟨fun g => s.full g⟩
  letI : P.sun.Faithful := ⟨fun h => s.faithful h⟩
  exact Functor.FullyFaithful.ofFullyFaithful _

section
omit [Serre.Available]

variable {C : Ac} [Abel C] {X Y A B : C} (c : Sq X A) (d : Sq Y B)

/-- Turn a through-fog cost window into a cloth. -/
def cloth : Cloth X A where
  hi := c.hi
  lo := c.lo
  le := c.lo_le_hi
  showAt := c.proj
  onto := c.proj_epic
  ker := c.ker_proj

lemma reads_iff (x : El X) (a : El A) : (cloth c).Reads x a ↔ c.has x a :=
  by
    conv_rhs => rw [← c.span_proj, Sq.span_has]
    exact Iff.rfl

lemma via {f : Mor X Y} {g : Mor A B} (h : c.Square d f g) :
    (cloth c).Via (cloth d) f g := by
  intro _ _ k
  rw [reads_iff] at k ⊢
  exact h k

end

namespace Spine.Pilot

variable {P} {h : P.Fits b n} {t : Spine P} (H : t.Pilot h)

variable {c c' : Cell t}

def hCanvas (k : c.On) : Cloth c.wire (P.sun.obj c.hObj) :=
  cloth (H.hGood k).sq

def vCanvas (k : c.On) (d) : Cloth c.wire (P.sun.obj (c.vObj d)) :=
  cloth (H.vGood k d).sq

lemma hHi (k : c.On) : (H.hCanvas k).hi = c.mark (fun _ => P.k c.y false) :=
  (H.hGood k).sq_hi.trans (H.reports k false)

lemma vHi (k : c.On) (d) : (H.vCanvas k d).hi = c.mark (c.stack d false) := by
  apply (H.vGood k d).sq_hi.trans
  apply congrArg P.sea.fuse.cut
  funext ⟨j, i⟩
  exact (c.cut_v d false j i).symm

lemma hLo (k : c.On) : (H.hCanvas k).lo = c.mark (fun _ => P.k c.y true) :=
  (H.hGood k).sq_lo.trans (H.reports k true)

lemma vLo (k : c.On) (d) : (H.vCanvas k d).lo = c.mark (c.stack d true) := by
  apply (H.vGood k d).sq_lo.trans
  apply congrArg P.sea.fuse.cut
  funext ⟨j, i⟩
  exact (c.cut_v d true j i).symm

variable {f : c.By c'}

lemma vVia {d d'} (g : Toll c c' d d' f) :
    (H.vCanvas g.src d).Via (H.vCanvas g.dst d') (Cell.push f)
      (P.sun.map (c.vMap c' d d' f)) :=
  via _ _ ((H.vGood g.src d).square (H.vGood g.dst d') _
    (H.vPush g false) (H.vPush g true))

lemma hVia (g : Tollbook c c' f) :
    (H.hCanvas (g.row 0).src).Via (H.hCanvas (g.row 0).dst) (Cell.push f)
      (P.sun.map (c.hMap c' f)) :=
  via _ _ ((H.hGood (g.row 0).src).square (H.hGood (g.row 0).dst) _
    (H.hPush g false) (H.hPush g true))

end Spine.Pilot

/-! ## Stagger -/

namespace Spine

variable {P} {h : P.Fits b n} {t : Spine P} (H : t.Pilot h)

lemma Cell.advance (c : Cell t) (d l) :
    c.stack (d+1) l = fun j => P.υ j (c.y + stagger P.ε (shift d) j) l := by
  funext j; rw [stack, Pawn.yaw, stepFee_eq]; rfl

def Pilot.bolt {c : Cell t} (k : c.On) :
    Bolt H.fold (P.sun.obj c.hObj) (fun d => P.sun.obj (c.vObj (d+1))) where
  x := c.w
  y := c.y
  live := k.live
  pos := k.pos
  wire := c.wire
  atts := c.mark
  tide := H.tide k
  c := H.hCanvas k
  d i := H.vCanvas k (i+1)
  c_hi := H.hHi k
  c_lo := H.hLo k
  d_hi i := by rw [H.vHi k, c.advance]
  d_lo i := by rw [H.vLo k, c.advance]

namespace Pilot

variable {c c' : Cell t}

lemma prev (k : c.On) (d) :
    (H.bolt k).prev d = (H.vCanvas k d).hi := by
  rw [H.vHi k]
  change c.mark (fun j => P.υ j (c.y + stagger P.ε (shift d+1) j) false) = _
  apply congrArg
  have e : shift d + 1 = 3 - d := by unfold shift; ring
  funext j; rw [e, Cell.stack, yaw_eq]; rfl

lemma align {f : c.By c'} (g : Tollbook c c' f) (d) :
    (H.bolt (g.row 0).src).Align (H.bolt (g.row 0).dst) d
      (P.sun.map (c.hMap c' f)) (P.sun.map (c.vMap c' (d+1) (d+1) f)) := by
  refine ⟨_, H.hVia g, H.vVia (g.row (d+1)), ?_⟩
  rw [H.prev, H.prev]
  intro x hx
  obtain ⟨_, r⟩ := Cloth.reads_mem _ hx
  exact (H.vVia (g.row d) r).mem

lemma via_step (k : c.On) (d) :
    ((H.bolt k).d d).Via ((H.bolt k).d d.succ) (aid _)
      (P.sun.map (c.vMap c (d+1) (d+2) (MX.id _ _))) := by
  have q := H.vVia (H.step k d)
  rw [Cell.push_id] at q
  exact q

-- Speeds up comparison of projected year categories.
set_option backward.isDefEq.lazyProjDelta false in
def weave : Weave H.fold (t.axle.post P.sun) (t.jib.post P.sun) where
  live _ := id
  bolt x u := H.bolt (c := t.slot x u)
  step d x u k := H.via_step (c := t.slot x u) k d
  test d x _ _ f k l := H.align (H.nav (v := x) f k l) d
  edge d _ _ f u k l := H.align (H.stroke (u := u) f k l) d

def tack : Tack t.axle t.jib :=
  Tack.ofPost P.sun_ff H.weave.tack

end Pilot
end Spine

end OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn
