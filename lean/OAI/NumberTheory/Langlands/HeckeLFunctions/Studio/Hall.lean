module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Panorama.Project
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Panorama.Air
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Studio
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.Face
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Match
public import OAI.NumberTheory.Langlands.WireSys.Attained
import OAI.NumberTheory.Langlands.HeckeLFunctions.Panorama.Sees

/-!
# Inputs for producing axes readings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Studio

open scoped Ac
open FundamentalCurve Pairing Shadow TimeGroup _root_.CategoryTheory

variable {C : Ac.{0}} [Tensor C]
  {T : Scope C} {k : Type} [Field k] (U : Studio T k)

structure Plan (S : Scope C) (n : ℕ) where
  G : Ground
  A : Arena G
  d : S.Dress A k
  P : Panorama S T (Fin n) (U.Pose n)

variable {S : Scope C} {n : ℕ}

namespace Plan
variable {U} (B : U.Plan S n)

abbrev W := B.d.W

theorem size (X : C) : U.W.size (T.i X) = B.W.size (S.i X) :=
  (U.d.size X).trans ((B.P.mass X).symm.trans (B.d.size X).symm)

theorem live (X : B.W.C) : 0 < U.W.size X ↔ 0 < B.W.size X :=
  iff_of_eq (congrArg (fun z => 0 < z) (B.size X))

abbrev e : U.W.Live ≃ B.W.Live := Pool.same B.live
abbrev pool := U.pool.relabel B.e
abbrev relabel (w : U.pool.Word) := w.relabel B.e

end Plan

structure Hall (S : Scope C) (n : ℕ) extends U.Plan S n where
  m : Model k toPlan.pool
  F : toPlan.W.Frame m
  stable : F.screen.Stable
  s : Scores A m.R

namespace Hall
variable {U} (B : U.Hall S n)

abbrev panel : S.Panel k U.pool U.label where
  model := Pool.orig B.e B.m
  screen := B.F.screen.original B.live
  stable := B.stable.original B.live

abbrev put := B.panel.put

abbrev Projects := B.P.Projects B.panel U.panel
abbrev meter := B.s.meter k

abbrev Single (i : Fin n) {X Y} (f : S.A X Y) (g : T.A X Y) : Prop :=
  B.P.Tracks f (fun p => U.W.tr (p i) g)

structure Valid : Prop where
  laws : B.W.Laws
  good : B.F.Good B.s
  play : Scores.Play B.m B.s
  regular : B.meter.Regular
  carries : B.meter.Carries B.meter.height
  air : B.P.Air U.d
  here i : ∀ᶠ m in B.P.U.f, B.P.z i m i = 1
  bound i : ∃ c, ∀ᶠ m in B.P.U.f, U.K.weight (B.P.z i m) ≤ c
  attained : S.sys.Attained
  scalar (a) (X) : B.P.Tracks (B.W.scalar a (S.i X)) (fun _ => U.W.scalar a (T.i X))
  unary {i X Y} {f : S.A X Y} {g} :
    B.Single i f g → U.W.rat g →
      B.W.rat f ∧ B.W.height f = U.W.height g
  rat {X Y} {f : S.A X Y} {g} :
    B.P.Tracks f g → U.Back g → B.W.rat f

structure Action where
  read : Axes.BG U.K n →ₐ[k] B.m.R
  axis : Fin n → U.m.R → B.m.R

namespace Action

variable {B} (a : B.Action)

abbrev axes : Axes U.K n where
  G := B.G
  A := B.A
  W := B.W
  e := B.e
  d := B.m
  F := B.F
  s := B.s
  read := a.read
  axis := a.axis

structure Sync : Prop where
  read (x) : B.Projects (a.read x) x.val
  axis i {x} : U.s.rat x →
    B.Projects (a.axis i x) (fun p => U.s.tr (p i) x)

structure Law : Prop extends a.Sync where
  law : a.axes.Law
  face (i) : Nonempty (a.axes.Face i)

end Action
end Hall

end OAI.NumberTheory.Langlands.HeckeLFunctions.Studio
