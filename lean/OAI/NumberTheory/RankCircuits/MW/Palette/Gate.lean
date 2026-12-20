/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Palette.Blur
public import OAI.NumberTheory.RankCircuits.MW.Palette.Ink

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW.Palette

open NSA Growth HX HX.Obj Square Cabinet Tango
open EmbedStd (up)
open scoped Square.CastFees Stage.Bounds Rotor.Hints

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [PlaceAPI] [SQ.Passage]
  {C : Cabinet} {S : Stage C.z} {R : Rotor C S} {ι : Type} [Fintype ι] [DecidableEq ι]
  (P : Palette R ι)

def gate (W : Mark ι) := ∏ i, C.lamp (P.x i) (P.ink (W i))

@[simp] theorem gate_zero : P.gate 0 = 1 := by simp [gate]

abbrev Permits (C : Cabinet) := @Valid ι (pigment C.E)

variable {W V : Mark ι} {z : ι → ℝ} {X : S.V.Flag}

theorem works (v : Permits C W) : C.Works (P.gate W) :=
  (Blur.prod fun i => Blur.refl (X:=(0:S.V.Flag)) (R:=R)
    ((P.ink_mark (v i)).works (P.x i))).left

theorem single (i : ι) (z) :
    P.gate (push (.single i) z) = C.lamp (P.x i) (P.ink z) := by
  unfold gate
  rw [Finset.prod_eq_single i]
  · rw [show push (.single i) z i = z by ext; simp [push,Pole.vec]]
  · intro j _ h
    rw [show push (.single i) z j = 0 by ext; simp [push,Pole.vec,h]]
    simp
  simp

/-- Consistency hypotheses. -/
def Hazy (X : S.V.Flag) := ∀ L, Dim R X (P.loop L)

variable {P}

theorem Hazy.add (d : P.Hazy X) (u : Permits C W) (v : Permits C V) :
    Blur R X (P.gate (W+V)) (P.gate W * P.gate V) := by
  unfold gate
  rw [← Finset.prod_mul_distrib]
  apply Blur.prod; intro i
  rw [Pi.add_apply,map_add]
  exact (d (.single i)).tone_add (P.ink_mark (u i)) (P.ink_mark (v i))

theorem Hazy.pole (d : P.Hazy X) (a : Allowed C z) (L : Pole ι) :
    Blur R X (P.gate (push L z)) (C.lamp (P.loop L) (P.ink z)) := by
  cases L with
  | single i => rw [P.single]; exact .refl ((P.ink_mark a).works _)
  | plus i j h =>
    rw [show push (.plus i j h) z = push (.single i) z + push (.single j) z by
      ext; simp [push,Pole.vec,add_mul]]
    apply (d.add (a.push _) (a.push _)).trans
    rw [P.single,P.single]
    exact ((d (.single i)).loop_add (d (.single j)) (P.ink_mark a)).symm
  | minus i j h =>
    rw [show push (.minus i j h) z = push (.single i) z + push (.single j) (-z) by
      ext; simp [push,Pole.vec,sub_eq_add_neg,add_mul]]
    apply (d.add (a.push _) (a.neg.push _)).trans
    rw [P.single,P.single,map_neg]
    exact (Dim.loop_sub (x:=P.x i) (y:=P.x j) (d (.minus i j h)) (d (.single j)) (P.ink_mark a)).symm

theorem Hazy.push (d : P.Hazy X) (v : Permits C W) (a : Allowed C z) (L : Pole ι) :
    Blur R X (P.gate (W + push L z)) (C.lamp (P.loop L) (P.ink z) * P.gate W) := by
  rw [mul_comm]
  exact (d.add v (a.push L)).trans ((d.pole a L).times (P.works v))
