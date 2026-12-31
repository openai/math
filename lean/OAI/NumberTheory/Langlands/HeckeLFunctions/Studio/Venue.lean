module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Studio.Hall
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Desk
public import OAI.NumberTheory.Langlands.Colors

/-!
# Venue to produce all axis scores
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Studio

open FundamentalCurve Shadow Scope
open scoped Ac ENNReal

variable {C : Ac.{0}} [Tensor C] {S T : Scope C} {k : Type} [Field k]
  {U : Studio T k} {n : ℕ}

structure Venue (U : Studio T k) (S : Scope C) (n : ℕ) where
  P : Panorama S T (Fin n) (U.Pose n)
  k₀ : Scalars C k
  r : S.Flares n

namespace Venue
variable (V : U.Venue S n)

abbrev plan : U.Plan S n where
  G := void
  A := space
  d := V.r.total.dress V.k₀
  P := V.P

abbrev D : S.Desk k := ⟨V.k₀, V.plan.pool⟩

abbrev Single (j : Fin n) {X Y} (f : S.A X Y) (g : T.A X Y) :=
  V.P.Tracks f (fun p => U.W.tr (p j) g)

structure Valid : Prop where
  family : V.D.Family V.r
  attained : S.sys.Attained
  scalar (a) (X) : V.P.Tracks (V.plan.W.scalar a (S.i X)) (fun _ => U.W.scalar a (T.i X))
  air : V.P.Air U.d
  here i : ∀ᶠ m in V.P.U.f, V.P.z i m i = 1
  bound i : ∃ c, ∀ᶠ m in V.P.U.f, U.K.weight (V.P.z i m) ≤ c
  per {j X Y} {f : S.A X Y} {g} :
    V.Single j f g → U.W.rat g →
      ∀ i, V.r.cost i f = if i = j then ENNReal.ofReal (U.W.height g) else 0
  finite {X Y} {f : S.A X Y} {g} :
    V.P.Tracks f g → U.Back g → ∀ i, V.r.cost i f ≠ ⊤

namespace Valid

variable {V} (v : V.Valid)

abbrev hall : U.Hall S n where
  toPlan := V.plan
  m := V.D.m
  F := V.D.F V.r.total
  stable := v.family.all.stable
  s := V.D.s V.r.total

abbrev colors (a : v.hall.Action) : a.axes.Colors :=
  ⟨fun i => V.D.s (V.r.beam i)⟩

include v in
theorem per_total {j X Y} {f : S.A X Y} {g}
    (hf : V.Single j f g) (hg : U.W.rat g) :
    V.r.total.cost f = ENNReal.ofReal (U.W.height g) := by
  show ∑ i, V.r.cost i f = _
  simp only [v.per hf hg, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end Valid
end Venue

end OAI.NumberTheory.Langlands.HeckeLFunctions.Studio
