module

public import OAI.NumberTheory.Langlands.OCRealization
public import OAI.NumberTheory.Langlands.OC.BudgetBasic
public import OAI.NumberTheory.Langlands.OC.Incarnation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BoundCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LTensor

/-!
# Ordinary local matrices

For Paper 1 Definition `amb:ordinary`, we give local actions via
bounded arrows. These come with incarnation laws on tame matrices,
compatibility with global action and cost recovery (inequality).
Here the definitions and theorem interface.

`Realization.loc` is defined directly on wires. `atPlace` is the
bundled incarnation (same map). `loc_global` uses `showArrow`,
i.e., `v.showing`.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC


open scoped Ac
open ArithmeticIntersections
open Arith.Rendering

variable {s : Scale} {B : Base} (r : Realization s B)
  {F : LField} (v : Place F) [(B.place F v).Central]

namespace Realization

@[expose] def LocSpec (A C : Wire s) (M : Mat A.space C.space v.Comp)
    (f : Mor ((B.place F v).atL (r.obj A).inB) ((B.place F v).atL (r.obj C).inB)) : Prop :=
  ∀ N : Mat A.space C.space F, N.Admissible →
    ∀ t : ℝ, (M - N.atPlace v).AtMost t →
      (B.place F v).HasBound
        (f - showArrow (B.place F v).atL (r.obj A) (r.obj C) (r.map A C N)) t

def loc (A C : Wire s) (M : Mat A.space C.space v.Comp) :
    Mor ((B.place F v).atL (r.obj A).inB) ((B.place F v).atL (r.obj C).inB) :=
  open Classical in
  if h : ∃ f, r.LocSpec v A C M f then h.choose else 0

lemma locSpec_of_exists (A C : Wire s) (M : Mat A.space C.space v.Comp)
    (h : ∃ f, r.LocSpec v A C M f) : r.LocSpec v A C M (r.loc v A C M) := by
  unfold loc
  split
  · exact h.choose_spec
  · contradiction

abbrev atPlace [B.R.SlopeTensor] : Incarnation s (B.place F v).L v.Comp where
  atom X := (B.place F v).atL (r.atom X).inB
  map := r.loc v

end Realization

class LocalAPI : Prop where
  loc_law {s : Scale} {B : Base} [B.R.SlopeTensor] (r : Realization s B)
      {F : LField} (v : Place F) [(B.place F v).Central] :
    (r.atPlace v).Law Mat.Tame
  loc_bound {s : Scale} {B : Base} (r : Realization s B)
      {F : LField} (v : Place F) [(B.place F v).Central]
      (A C : Wire s) {M : Mat A.space C.space v.Comp} (h : M.Tame)
      {t} (ht : M.AtMost t) :
    (B.place F v).HasBound (r.loc v A C M) t
  loc_global {s : Scale} {B : Base} (r : Realization s B)
      {F : LField} (v : Place F) [(B.place F v).Central]
      (A C : Wire s) {M : Mat A.space C.space F} (h : M.Admissible) :
    r.loc v A C (M.atPlace v) =
      showArrow (B.place F v).atL (r.obj A) (r.obj C) (r.map A C M)

namespace Realization

export LocalAPI (loc_law loc_bound loc_global)

end Realization

end OAI.NumberTheory.Langlands.OC
