module

public import OAI.NumberTheory.Langlands.LatticeModifications.Capstan.Port
public import OAI.NumberTheory.Langlands.TriCat.Thick
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Generate
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.MarkPrice
import OAI.NumberTheory.Langlands.TriCat.TriAPI
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact

/-!
# Buffered supports

Passing from a footprint to its buffered enlargement, one gets
actual uniform killing (not merely support on the enlargement).
Consequently cuts and narrow-band splits retain support up to a
one-step erosion. These are pointwise lemmas for a single buffer step.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Capstan

open _root_.CategoryTheory Limits DG Calibration Collapse Kneeboard

/-- Buffered inclusion of footprints. -/
@[expose] public def Inset (d : Desk) (x y : d.E) : Prop :=
  ∃ t, y + t = d.top ∧ (d.apart x t ∨ d.apart t x)

private lemma cross {D C : TriCat.{0}} {E : Type} [AddCommMonoid E]
    {A : Collapse.Action C E} {L : Lift D A}
    {d e f : E} {k : ℕ} {X : D}
    (apart : ∀ Y, L.Supported d Y → L.Supported f Y → IsZero Y)
    (top : L.Kill (k • (e + f)) X)
    (h : L.Supported d X) :
    L.Kill (k • e) X := by
  -- `f` acts invertibly on `d`-support
  have isom (Y : D) (hy : L.Supported d Y) : IsIso (L.arrow (k • f) Y) := by
    obtain ⟨Z, p, t⟩ := D.cone (L.arrow (k • f) Y)
    exact t.iso₁ (apart _ (hy.right t.ext (hy.twist _))
      ((Lift.supported_cone t).mono (Dom.nsmul _ _)))
  rw [smul_add] at top
  have := isom _ (h.twist (k • e))
  rw [Lift.kill_iff, ← cancel_mono (L.F.map (L.arrow (k • f) _)), zero_comp]
  exact Lift.map_chain top

namespace Wheel

variable {d : Desk} {C D : DGCat.{0}} [Stable C] [Stable D]
    (W : Wheel d C D)
    {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    {P : Price C.triCat} {Q : Price D.triCat}
    {S : ActionA C.triCat.ac N}
    {x y : d.E} {X Y Z : C.triCat}

@[expose] public def zone (x : d.E) (X : C.triCat) : Prop :=
  sp W.m x (W.L.obj X)

/-- Few tests suffice for a complementary split. -/
@[expose] public def tests (x y : d.E) : List d.E :=
  [W.k • x, W.k • y, (20 : ℕ) • W.k • x, (20 : ℕ) • W.k • y]

private def lift : Lift C.triCat W.law.action where
  toRawAction := Mark.raw W.a
  F := W.L.h
  exact_F := W.L.exact
  comp := W.backs

public lemma thick (x : d.E) : C.triCat.Thick (W.zone x) where
  toStable := W.lift.stable x
  retract r h := Lift.Supported.of_retract (L := W.lift) h r.i r.r r.retract

public lemma twist (y : d.E) (h : W.zone x X) : W.zone x ((W.a y).obj X) :=
  Lift.Supported.twist (L := W.lift) h y

public lemma reduce (h : W.zone (W.k • x) X) : W.zone x X :=
  Lift.Supported.mono (L := W.lift) h (Dom.nsmul _ _)

private lemma killed (i : Inset d x y) (h : W.zone x X) :
    W.lift.Kill (W.k • y) X := by
  obtain ⟨t, top, h'⟩ := i
  refine cross (L := W.law.action.liftId) (d := x) (e := y) (f := t)
    (X := W.L.obj X) (fun Z a b => ?_) ?_ h
  · exact h'.elim (fun e => W.apart e Z a b) (fun e => W.apart e Z b a)
  · rw [top]
    exact W.zero _

public lemma sub (i : Inset d x y) : W.zone x ≤ W.zone y :=
  fun _ h => ⟨_, W.pos, W.killed i h⟩

variable {W} (h : W.Ready P Q S)
include h

private def Ready.lens : W.lift.Lens where
  P := P
  Q := Q
  display := {
    exact := W.L.exact
    high := h.shows.high
    low := h.shows.low
    charge := fun X => by simpa using! h.shows.charge X
  }

public lemma Ready.retain (i : Inset d x y)
    (low : LowGear Q (W.m (W.k • y)))
    (t : C.triCat.ext X Y Z) {a b : ℝ}
    (x' : P.High a X) (z : P.Low b Z)
    (gap : b + 1/1000 ≤ a + 1) (hy : W.zone x Y) :
    W.zone y X ∧ W.zone y Z := by
  obtain ⟨l, r⟩ := h.lens.retain t x' z (h.lens.toll_of_target low.low)
    gap (W.killed i hy)
  exact ⟨⟨_, W.pos, l⟩, ⟨_, W.pos, r⟩⟩

public lemma Ready.board (eq : x + y = d.top) (low : W.Low Q (W.tests x y)) :
    Gantry P Q W.L W.m (W.k • x) (W.k • y) (W.a (W.k • x)) (W.a (W.k • y)) := by
  refine ⟨W.law, W.backs _, W.backs _, ?_, ?_, ⟨_, h.shows⟩, ?_, ?_, ?_, ?_⟩
  · rw [← smul_add, eq]; exact W.zero
  · rw [← smul_add, eq]; exact W.flat
  all_goals exact low _ (by simp [tests])

public lemma Ready.narrow (eq : x + y = d.top) (low : W.Low Q (W.tests x y))
    {p} (n : P.Ioc p (p + 1/100) X) :
    ∃ A B, C.triCat.ext A X B ∧ W.zone x A ∧ W.zone y B ∧
      P.Ioc (p - 1/10) (p + 1/10) A ∧ P.Ioc (p - 1/10) (p + 1/10) B := by
  have g := h.board eq low
  obtain ⟨A, B, t, ⟨ha, la⟩, ⟨hb, lb⟩, ka, kb⟩ := h.lens.split n (by linarith)
    (δ := 1/1000) (by norm_num) (by linarith)
    (d := W.k • x) (e := W.k • y)
    (h.lens.toll_of_target g.lowE.low) (h.lens.toll_of_target g.lowF.low)
    (g.zero (W.L.obj X))
  exact ⟨A, B, t, ⟨_, W.pos, ka⟩, ⟨_, W.pos, kb⟩,
    ⟨P.high_mono ha (by linarith), P.low_mono la (by linarith)⟩,
    P.high_mono hb (by linarith), P.low_mono lb (by linarith)⟩

end Wheel
end OAI.NumberTheory.Langlands.LatticeModifications.Capstan
