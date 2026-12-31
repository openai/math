module

public import OAI.NumberTheory.Langlands.AR.BuilderAPI
public import OAI.NumberTheory.Langlands.LMS.Stage.Cylinders

/-!
# Building a passive ladder in an arithmetic stage

Each grade block gives an arithmetic system and appending a fixed row
of dimension 1 gives a cylinder. Thus a register on such a row gives a
passive ladder under `[ColumnTheorem]` and upstream interfaces.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS

open Arrows Rows

namespace Stage

variable {C : Ac.{0}} [Tensor C] [Rows C] {I : Type} {n : I → ℝ}
variable [AtlasTheory] (U : Stage C n)
variable [AtlasTheorem]

theorem len_gen {g} (X : block g) :
    len _ ((U.table g).ar.gen X) = blockDim X :=
  ((U.table g).gen.indicators.len_gen X).trans (U.generic.mass X)

theorem flat_table (g) : (U.table g).ar.Flat :=
  (U.link g).flat.ar

variable [Scene.LiftTheorem] [AR.FillTheorem]
variable {h : Grade C} (g : Grade C) (P : block h)

/-- Cylinder appending `P`. -/
@[instance_reducible]
def column : AR.Cylinder (T := (U.table h).ar) P (U.table g).ar (U.table (g*h)).ar where
  left := (U.leftCyl g P).ar
  right X u := (U.rightCyl X h).ar.genSub (X := P) u
  rightWin v X _ _ u := (U.rightCyl X h).ar.winSub v (X := P) u
  gate e := (U.leftCyl g P).tracks_ar.cell (U.leftCyl g P).tracks_ar
    (U.leftCyl_sends g e.hom)

theorem column_gate (e : IsoA P P) (X : block g) :
    ((U.column g P).gate e).row.app X = (blockTensor g h).map (aid X) e.hom :=
  rfl

theorem column_clocked :
    (U.column g P).Clocked (U.table h).stationary (U.table g).stationary
      (U.table (g*h)).stationary where
  left := (U.leftCyl g P).tracks_ar.clocks
  right v X z _ _ u := (U.rightCyl X h).tracks_ar.clocks v P z _ _ u

end Stage

class ColumnTheorem : Prop where
  valid {C : Ac.{0}} [Tensor C] [Rows C] {I : Type} {n : I → ℝ}
    [AtlasTheory] [AtlasTheorem] [Scene.LiftTheorem] [AR.FillTheorem]
    (U : Stage C n) (hr : U.ht.Rect)
    {h} (g : Grade C) (P : block h) (hP : blockDim P = 1) :
    (U.column g P).Valid
  swap {C : Ac.{0}} [Tensor C] [Rows C] {I : Type} {n : I → ℝ}
    [AtlasTheory] [AtlasTheorem] [Scene.LiftTheorem] [AR.FillTheorem]
    (U : Stage C n)
    {h} (g : Grade C) (P : block h) :
    (U.column g P).CanSwap (U.column (g*h) P)

namespace Stage

alias column_valid := ColumnTheorem.valid
alias column_swap := ColumnTheorem.swap

variable {C : Ac.{0}} [Tensor C] [Rows C] {I Ω : Type} {n : I → ℝ}

/-- Successive grades appending `h` each time. -/
@[instance_reducible]
def rung (g h : Grade C) : ℕ → Grade C :=
  Nat.rec g (fun _ k => k * h)

theorem rung_zero (g h : Grade C) : rung g h 0 = g := rfl

theorem rung_succ (g h : Grade C) (i) : rung g h (i+1) = rung g h i * h := rfl

variable [AtlasTheory] [AtlasTheorem] [Scene.LiftTheorem] [AR.FillTheorem] [ColumnTheorem]

/-- Builder starting at grade `g`, using a register at grade `h`. -/
@[instance_reducible]
def builder (U : Stage C n) (hr : U.ht.Rect)
    {h} (g : Grade C) {P : block h}
    (reg : AR.Register (R := (U.table h).ar) Ω P) :
    AR.Builder n Ω where
  T := (U.table h).ar
  t_flat := U.flat_table h
  P := P
  reg := reg
  R i := (U.table (rung g h i)).ar
  flat i := U.flat_table _
  gen_dense i Z := by
    obtain ⟨X, _, j, p, hj, hp⟩ := (U.table (rung g h i)).filled_ar.gen Z
    exact ⟨X, ⟨.span j p hj hp⟩⟩
  loc_dense i v Z := by
    obtain ⟨X, a, b, _, _, j, p, hj, hp⟩ := (U.table (rung g h i)).filled_ar.loc v Z
    exact ⟨X, a, b, ⟨.span j p hj hp⟩⟩
  clock i := (U.table _).stationary
  cyl i := U.column (rung g h i) P
  valid i := U.column_valid hr _ _ ((U.len_gen P).symm.trans reg.unit)
  clocks i := (U.column_clocked _ _).left
  swap i := U.column_swap _ _

end Stage
end OAI.NumberTheory.Langlands.LMS
