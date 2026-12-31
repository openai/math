module

public import Mathlib.Data.Fintype.WithTopBot
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public import OAI.NumberTheory.Langlands.Recording.Layers
public import OAI.NumberTheory.Langlands.AbelLength

/-! # Two filtrations -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open Recording
open scoped Ac

abbrev Label (J : Type) := WithTop (WithBot J)

section

variable {E D : Ac.{0}}

structure Frame (T : E) (J : Type) where
  X : E
  Z : E
  z : Mor Z T
  h : Mor Z X
  e : J → Mor X X

variable {T : E} {J : Type} [Fintype J]

namespace Frame

variable (F : Frame T J)

structure Valid [Abel E] : Prop where
  monic : F.z.Monic
  idem (j : J) : F.e j ≫ₐ F.e j = F.e j
  diff {i j : J} : i ≠ j → F.e i ≫ₐ F.e j = 0
  total : ∑ j, F.e j = aid _

def on (G : AF E D) {B : D} (u : IsoA (G T) B) : Frame B J where
  X := G F.X
  Z := G F.Z
  z := G.map F.z ≫ₐ u.hom
  h := G.map F.h
  e j := G.map (F.e j)

def sign (s : J → Bool) : Mor F.X F.X :=
  ∑ j, if s j then -F.e j else F.e j

variable [Abel E]

def off (s : Set J) : Mor F.X F.X :=
  ∑ j ∈ (sᶜ).toFinite.toFinset, F.e j

def pocket (s : Set J) : Sb T := F.z.push (F.h ≫ₐ F.off s).ker

variable [LinearOrder J]

abbrev label (j : J) : Label J := ↑(j : WithBot J)


def flag (s : Set (Label J)) : Sb T :=
  open Classical in
    if ⊤ ∈ s then ⊤ else if ⊥ ∈ s then F.pocket (label ⁻¹' s) else ⊥

structure Trim (P : Layers T (Label J)) (r : Length E ℝ) (cost : ℝ) : Prop where
  valid : P.Valid
  within (l) : P.span (Set.Iic l) ≤ F.flag (Set.Iic l)
  strip : ∑ l, r (P.cut l (F.flag (Set.Iio l))).obj ≤ cost * r T

end Frame

end

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
