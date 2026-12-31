module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Observe
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Route
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Wires
public import OAI.NumberTheory.Langlands.WireSys.Act
public import OAI.NumberTheory.Langlands.WireSys.Triple
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic

/-!
# The seed wire and relative poses in a horizontal action

Bridge from chart-specific notions to neutral wire language.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage

open ArithmeticIntersections
open scoped Ac
open Arith

variable (d : Stage)

abbrev wires := d.R.wires

/-- The seed wire. -/
abbrev spindle : d.R.N := (d.neutral 0).inN

abbrev double := d.spindle ⊗ₒ d.spindle
abbrev tripleWire := d.spindle ⊗ₒ d.double
abbrev panWire : d.R.N := (d.neutral d.w).inN

theorem spindle_pos : 0 < d.wires.mass d.spindle :=
  (d.rank_pos 0).trans_eq (Sb.rk_top d.seed.gen).symm

section Cylinders

open Tip

abbrev p1 := d.wires.rankCyl d.spindle (X := d.spindle)
abbrev p2 := d.wires.rankLCyl d.spindle (Y := d.spindle)
abbrev p12 := d.wires.rankCyl12 d.spindle (X := d.spindle) (Y := d.spindle)
abbrev p13 := d.wires.rankCyl13 d.spindle (X := d.spindle) (Z := d.spindle)
abbrev p23 := d.wires.rankLCyl d.spindle (Y := d.double)

theorem p1_eq (p) : d.p1 p = d.L₁ p := d.R.wires_cyl ..
theorem p2_eq (p) : d.p2 p = d.L₂ p := d.R.wires_lcyl ..
theorem p23_eq (p) : d.p23 p = d.L₂₃ p := d.R.wires_lcyl ..

private theorem iso_eq (e : Tip) (p) :
    d.wires.map (e.iso d.spindle).hom (d.wires.ten.cyl d.spindle p) = e.cyl d.seed p := by
  rw [d.R.wires_cyl]
  have h : d.R.nGen.map (e.iso d.spindle).hom = (e.iso d.seed.gen).hom := by
    calc
      _ = (d.duo.tensor d.seed).map d.trio (e.iso d.seed.obj).hom := by cases e <;> rfl
      _ = _ := e.iso_map _
  change (d.R.nGen.map (e.iso d.spindle).hom).push _ = _
  rw [h]; rfl

theorem p12_eq (p) : d.p12 p = d.L₁₂ p := d.iso_eq mid p

theorem p13_eq (p) : d.p13 p = d.L₁₃ p := by
  rw [WireSys.rankCyl13_apply, TensorPP.cyl13, TensorPP.cyl12, ← d.wires.map_seq]
  rw [← Tip.iso_last]
  exact d.iso_eq last p

variable {S : Type*} [MeasurableSpace S]

theorem push1 (x : Meter (d.wires.pred d.spindle) S) : x.push d.p1 = x.push d.L₁ :=
  Meter.ext fun _ _ => d.p1_eq _
theorem push2 (x : Meter (d.wires.pred d.spindle) S) : x.push d.p2 = x.push d.L₂ :=
  Meter.ext fun _ _ => d.p2_eq _

variable (x : Meter (d.wires.pred d.double) S)

theorem push12 : x.push d.p12 = x.push d.L₁₂ := Meter.ext fun _ _ => d.p12_eq _
theorem push13 : x.push d.p13 = x.push d.L₁₃ := Meter.ext fun _ _ => d.p13_eq _
theorem push23 : x.push d.p23 = x.push d.L₂₃ := Meter.ext fun _ _ => d.p23_eq _

end Cylinders

variable {Z : Type*} [Group Z]

/-- A horizontal action extending scalar trajectories. -/
def Drives (D : d.wires.SubRightAct Z) (time : Z → ℝ) : Prop :=
  ∀ {X} {x : ℝ → d.wires.pred X}, d.Horizontal (d.R.ofN X) x →
    D.sub.mem (x 0) ∧ ∀ z, D.eval z (x 0) = x (time z)

/-- We only require the tangency hypothesis on one wire here. -/
def Checks (D : d.wires.SubRightAct Z) (p : Nat.Primes)
    (e : (d.P.place p).Eval) (z : Z) :=
  ∀ x : d.wires.pred d.panWire, D.sub.mem x → d.Meets e x (D.eval z x)

abbrev seedMem (D : d.wires.SubRightAct Z) (x : d.wires.pred d.spindle) := D.sub.mem x
abbrev duoMem (D : d.wires.SubRightAct Z) (x : d.wires.pred d.double) := D.sub.mem x
abbrev panMem (D : d.wires.SubRightAct Z) (x : d.wires.pred d.panWire) := D.sub.mem x
abbrev seedEval (D : d.wires.SubRightAct Z) (z : Z) (x : d.wires.pred d.spindle) := D.eval z x
abbrev duoEval (D : d.wires.SubRightAct Z) (z : Z) (x : d.wires.pred d.double) := D.eval z x
abbrev panEval (D : d.wires.SubRightAct Z) (z : Z) (x : d.wires.pred d.panWire) := D.eval z x

namespace Drives

variable {d} {D : d.wires.SubRightAct Z}

private theorem tracks {X Y : d.R.N} {p : d.wires.pred X} {q : d.wires.pred Y}
    (hp : D.sub.mem p) (hq : D.sub.mem q) (f : Mor X Y) :
    D.sub.mem (p ⊓ d.wires.pre f q) ∧
    ∀ z, D.eval z (p ⊓ d.wires.pre f q) =
      D.eval z p ⊓ d.wires.pre f (D.eval z q) := by
  let x : D.sub.sys.pred X := ⟨p,hp⟩
  let y : D.sub.sys.pred Y := ⟨q,hq⟩
  let s := x ⊓ D.sub.sys.pre f y
  refine ⟨D.sub.incl_mem s, fun z => ?_⟩
  change D.eval z (D.sub.incl s) =
    D.eval z (D.sub.incl x) ⊓ d.wires.pre f (D.eval z (D.sub.incl y))
  rw [D.eval_incl,D.eval_incl,D.eval_incl]
  dsimp only [s]
  rw [(D.action.act z).app_inf, (D.action.act z).app_pre]
  rfl

private theorem pre : ∃ f : Mor d.panWire d.spindle, ∀ x, d.wires.pre f x = d.packQ.pull x := by
  obtain ⟨f,h⟩ := d.integral (Nat.zero_le d.w)
  exact ⟨f,fun x => congrArg (·.pull x) h⟩

variable {time : Z → ℝ} (h : d.Drives D time) [d.Stable]
include h

theorem move (c : d.Chart) {t s} (ts : d.Short t s) (E) :
    d.duoMem D ((c.move t s).cell E) ∧ ∀ z,
      d.duoEval D z ((c.move t s).cell E) = (c.move (t + time z) (s + time z)).cell E := by
  simpa only [add_zero] using h (X := d.double)
    (x := fun r => (c.move (t+r) (s+r)).cell E)
    (c.horizontal_move ts E)

theorem pan {x} (hx : d.seedMem D x) :
    d.panMem D (d.unpack 0 x) ∧ ∀ z,
      d.panEval D z (d.unpack 0 x) = d.unpack (time z) (D.eval z x) := by
  have fit : d.g.S.mass ≤ (d.T d.w).width := by
    simpa only [shift_zero] using (d.Sfit 0).le
  obtain ⟨a,b⟩ := h (X := d.panWire) (x := d.strip) (d.horizontal_slot fit)
  obtain ⟨f,hf⟩ := pre (d := d)
  have m := tracks a hx f
  simp only [hf,b] at m
  exact m

theorem meets {x} (hx : d.seedMem D x)
    {p e z} (check : d.Checks D p e z) :
    d.Meets e (d.unpack 0 x) (d.unpack (time z) (D.eval z x)) := by
  rw [← (h.pan hx).2 z]
  exact check _ (h.pan hx).1

end Drives

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage
