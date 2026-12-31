module

import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.ATBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BraidTotal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SharpDefs
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SizeBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful
import OAI.NumberTheory.Langlands.ExactA.CokIsoSquare
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Sharp.QLSharp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Sharp
import Mathlib.Tactic.Linarith

/-!
# Spare places for points

Two torsion objects each spending their degree fully at their respective place
have zero tensor product if the places are coprime. Through a map of arithmetics,
this can be tested even for objects being read at a point of a smaller category.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Point

open ArithmeticIntersections Arith
open scoped Ac

variable {R S : Arith} (m : Map S R) (x : Point S)

/-- A place of the larger category away from a point in the smaller one. -/
def Spare (v : R.Place) : Prop :=
  ∀ (A : S.C) (X : R.C) [IsTorsion X], IsoA (m.c A) X →
    v.total X = R.deg X → x A = 0

variable [TotalKit R] {v w : R.Place} {X Y : R.C}

theorem spent_left [IsTorsion Y] (h : v.total Y = R.deg Y) :
    v.total (X ⊗ₒ Y) = R.deg (X ⊗ₒ Y) := by
  obtain ⟨A,p,ha,hp⟩ := R.cover' X
  have : IsBundle A := ⟨ha⟩
  have epi : (p ▷ₐ Y).Epic := (R.rightExact_right Y).map_epic hp
  have r := v.isBoundedSize_total
  apply le_antisymm (r.le_deg _)
  have z : (R.deg - v.total) Y = 0 := sub_eq_zero.mpr h.symm
  have a := r.compl.le_of_epic epi
  rw [r.compl.tensor_left A, z, mul_zero] at a
  exact sub_nonpos.mp a

theorem spent_disjoint (cp : v.Coprime w) [IsTorsion X] [IsTorsion Y]
    (hx : v.total X = R.deg X) (hy : w.total Y = R.deg Y) : IsZeroA (X ⊗ₒ Y) := by
  have b := tBraid X Y
  have a := Place.total_add_le_deg cp (X ⊗ₒ Y)
  rw [spent_left hy, v.isBoundedSize_total.iso b, spent_left hx, ← R.deg_iso b] at a
  apply R.deg_eq_zero.mp
  linarith only [a,R.deg_nonneg (X ⊗ₒ Y)]

theorem spare_or (cp : v.Coprime w) : Spare m x v ∨ Spare m x w := by
  unfold Spare
  by_contra! h
  rcases h with ⟨⟨A,X,_,i,hx,n⟩, ⟨B,Y,_,j,hy,q⟩⟩
  let k := (m.tc.mul A B).symm.trans (i.tensor j)
  have z := m.faithfulC.of_map_isZero ((spent_disjoint cp hx hy).of_iso k)
  apply mul_ne_zero n q
  rw [← x.tensor, x.iso (z.iso (IsZeroA.zero _)), x.zero]

variable {m x}

theorem Spare.map_isIso (sp : Spare m x v) {A B : S.C} (f : Mor A B)
    [IsBundle X] [IsBundle Y] {g : Mor X Y} (sharp : v.Sharp g)
    (i : IsoA (m.c A) X) (j : IsoA (m.c B) Y)
    (e : m.c.map f ≫ₐ j.hom = i.hom ≫ₐ g) (eq : x A = x B) :
    (x.rep.F.map f).IsIso := by
  let k := (m.exactC.map_exact f.exact_range).cokIso g.exact_range
    (m.exactC.map_epic f.range.proj_epic) g.range.proj_epic i j e
  have := Place.torsion_isogeny sharp.generic
  have z := sp _ _ k sharp.coker_total
  have r : x.arrow f = x B := by rw [arrow,z,sub_zero]
  have ep : (x.rep.F.map f).Epic := by rw [x.rep.epic_iff, x.rep_point,r]
  have mo : (x.rep.F.map f).Monic := by rw [x.rep.monic_iff, x.rep_point,r,eq]
  exact mo.isIso ep

end OAI.NumberTheory.Langlands.FundamentalCurve.Point
