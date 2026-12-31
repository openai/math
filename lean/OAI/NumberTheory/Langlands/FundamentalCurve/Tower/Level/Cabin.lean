module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Brass
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Rows
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Port
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Breeze
import OAI.NumberTheory.Langlands.FundamentalCurve.Route

/-!
# Square cabin and vents
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith HeckeLFunctions Align
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] {L : T.Level}
variable [L.BenchKit] [L.Running]
open scoped BenchKit
variable {H : Harmonic L.ground.K} {w : Bay L.ground}
variable {X : L.Spool}

open Context Wires.Denoms

@[expose] public section

variable (H w)

abbrev yDock := Dock.mk (H := H) (n := 2)
  (L.game.manifest L.score w) (L.game.raft w).data w.support

abbrev cabin := (yRack H w.S).booth (yDock H w)

def yVent (i : Fin 2) : Vent L ↑(w.Sᶜ) :=
  if i = 0 then breeze Subtype.val else Vent.still _ _

end

variable (i : Fin 2)

def ventOp (x : X.End) : Op L.Z X :=
  if i = 0 then fun z => X.gale z x else fun _ => x

omit [L.Running] in
lemma vent_samples (x : X.End) :
    (yVent w i).blow X x = ventOp i x ∘ Subtype.val := by
  unfold yVent ventOp; split <;> rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma vent_back {x : X.End} (hx : L.wires.score.Strict (X.send X x)) :
    ventOp i x ∈ L.yBack.alg X := by
  apply Spool.Crafted.back
  unfold Spool.Crafted Spool.dispatch ventOp
  split
  · change L.denoms.Sends (fun z => X.send X (X.wind X z x))
    simp_rw [Spool.send_wind]
    exact Sends.vertical hx
  · exact Sends.horizontal hx


omit [L.Running] in
lemma send_vent {x : X.End} (hx : L.wires.score.Strict (X.send X x)) (z) :
    X.send X (ventOp i x z) = L.wires.tr (![z,1] i) (X.send X x) := by
  fin_cases i
  · exact X.send_wind ..
  · exact (L.wires.score.tr_one hx.rat).symm

lemma reads_vent
    (hr : (yRack H w.S).Seeded) {f} (hf : X.Placed f)
    {x : X.End} (hx : L.score.Strict (f x))
    {a} (ha : (yRack H w.S).pricing a = onOp f ((yVent w i).blow X x)) (t) :
    L.game.read t a = L.score.tr (t i) (f x) := by
  rw [vent_samples] at ha
  obtain ⟨g,hg,rfl⟩ := hf
  have p := hg.pres L.frame_good
  have s' : L.wires.score.Strict (KEnd.hom (X.sendEnd x)) := p.strict_iff.mp hx
  have s : L.wires.score.Strict (X.send X x) := by rwa [Spool.hom_sendEnd] at s'
  have k := hr.separated (vent_back i s) ⟨_,hg,rfl⟩ ha
  refine (L.rigGame.see_all (yGrid _) hg
    (Background.unary (coord _ i) s') ?_ t).trans ?_
  · intro z
    rw [eval_coord, Spool.hom_sendEnd]
    exact (k z).trans (congrArg _ (KEnd.ext ((X.hom_sendEnd _).trans (send_vent i s z))))
  · rw [eval_coord]
    exact (p.tr _ s'.rat).symm



public lemma cabin_brass (port : L.game.Port L.score w)
    (hr : (yRack H w.S).Seeded) :
    Brass (yRack H w.S) (yDock H w) (yVent w i) w.C (w.unary i).toAddMonoidHom where
  cash {X} x hx := by
    rw [vent_samples]
    exact ⟨_,vent_back i ((X.strict_send X _).mpr hx),rfl⟩
  stamp u f hf a ha _ _ _ _ l m r hp s :=
    port.leg i _ (reads_vent i hr hf (s.1.strict (hp.trans l.le)) ha) l m r hp s

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
