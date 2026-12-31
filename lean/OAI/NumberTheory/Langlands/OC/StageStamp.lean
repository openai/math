module

public import OAI.NumberTheory.Langlands.OC.Stamp
public import OAI.NumberTheory.Langlands.OC.Stages
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic

/-!
Representatives, graphs, and stage notation
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections


@[expose] def winGraph {R : Arith} (v : R.Place) (a b : ℝ) (A B : R.Bundle)
    (f : Mor (v.reduce a b A.obj) (v.reduce a b B.obj)) :
    Sb (v.reduce a b (A.bip B).obj) :=
  ((v.reduce a b).map bip.inl + f ≫ₐ (v.reduce a b).map bip.inr).push ⊤

-- As in ArithmeticIntersections.Arith.PrintRat spRat_graph
open Arith Arith.Place in
theorem Stamp.graph {R : Arith} {v : R.Place} {a b : ℝ} {A B : R.Bundle} {u f}
    (k : Stamp v a b A B u f) (z : Specialization v) [z.Good] :
    z.sp a b (A.bip B) f.graph = winGraph v a b A B u := by
  rw [k.eq_print]
  have p := k.clear
  let C := A.bip B
  let ell := A.map C bip.inl
  let ver := B.map C bip.inr
  have l := v.printable_map A C bip.inl
  have r := v.printable_map B C bip.inr
  have lift : ell + f ≫ₐ ver = bip.lift (aid A.gen) f := by
    simp only [ell, ver, C, Bundle.map_inl, Bundle.map_inr, bip.lift, Mor.aid_seq]
  have s := l.add (p.seq r)
  have m : (v.printMap a b A C (ell + f ≫ₐ ver)).Monic := by
    have q := v.printable_map C A bip.fst
    apply Mor.Monic.of_seq (g := (v.reduce a b).map bip.fst)
    rw [← print_map _ _ _ C A, ← print_seq a b s q, Bundle.map_fst, lift, bip.lift_fst, print_aid]
    exact (IsoA.refl _).hom_monic
  have h := z.print_sp_monic a b s m ⊤
  rw [print_add a b l (p.seq r), print_seq a b p r, print_map, print_map,
    lift, Mor.push_top, bip.range_graph, z.sp_top] at h
  exact h.symm

namespace Realization

variable {s : Scale} {B : Base} (r : Realization s B)
  {F : LField} (v : Place F) (a b : ℝ)
  {X Y : Space s} {A C : B.R.Bundle}
  (x : r.toData.Stage X A) (y : r.toData.Stage Y C)

@[expose] def stageWin : Mat X Y v.Comp →
    Mor ((B.place F v).reduce a b A.obj) ((B.place F v).reduce a b C.obj) :=
  match x, y with
  | .mk W, .mk V => r.win v a b W V

variable [PathAPI] [WinAPI] {M : Mat X Y v.Comp}

theorem stageStamp (hm : M.AtMost 0) {N : Mat X Y F} (hN : N.Admissible)
    (e : (M - N.atPlace v).AtMost (-Arith.width a b)) :
    Stamp (B.place F v) a b A C (r.stageWin v a b x y M) (x.map y N) := by
  cases x with | mk W =>
  cases y with | mk V =>
  exact r.stamp W V hm hN e

end Realization
end OAI.NumberTheory.Langlands.OC
