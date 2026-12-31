module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Dress
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Panel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Higher
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Laws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Kit.Growth
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.FrameScreen
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.WireLaws

/-!
# Unary wiring data to construct axes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open scoped Ac
open FundamentalCurve Pairing Shadow TimeGroup _root_.CategoryTheory

variable {C : Ac.{0}} [Tensor C]

structure Studio (T : Scope C) (k : Type) [Field k] where
  G : Ground
  A : Arena G
  d : T.Dress A k
  D : d.W.Denoms
  pool : Pool d.W.Live
  m : Model k pool
  F : d.W.Frame m
  stable : F.screen.Stable
  s : Scores A m.R
  H : Harmonic G.K
  stage (c : Context G.Z) : Stage (fun _ : c.Pose => m)
  bg_subst {c d : Context G.Z} (u : c ⟶ d)
      {s : Finset pool.I} {f : d.Pose → m.R} :
      f ∈ (stage d).bg s → f ∘ u.act ∈ (stage c).bg s
  depth : G.Pt → m.R → EReal
  Denom : Pattern G.Z → (G.Z → G.Z → m.R) → Prop

namespace Studio
variable {T : Scope C} {k : Type} [Field k] (U : Studio T k)

abbrev W := U.d.W

abbrev K : Kit k where
  G := U.G
  g :=
    { Wire := U.W.Live
      pool := U.pool
      model := U.m
      stage := U.stage
      bg_subst := U.bg_subst
      depth := U.depth
      Denom := U.Denom }
  arena := U.A
  s := U.s
  H := U.H

abbrev label : U.W.Live → C := fun X => X.val
abbrev obj (w : U.pool.Word) : C := w.objAt U.label
abbrev panel : T.Panel k U.pool U.label where
  model := U.m
  screen := U.F.screen
  stable := U.stable

abbrev Pose (n : ℕ) := Fin n → U.G.Z
abbrev ct (n : ℕ) : Context U.G.Z := (U.K.ord n).c
abbrev Back {n} {X Y} (f : U.Pose n → T.A X Y) := U.D.Background (U.ct n) f

structure Valid : Prop where
  kit : U.K.Valid
  laws : U.W.Laws
  good : U.F.Good U.s
  denoms : U.D.Laws
  rep {n} (hn : 0 < n) {w : U.pool.Word} {x} (hx : x ∈ (U.stage (U.ct n)).bg w.rows) :
    ∃ f : U.Pose n → T.A (U.obj w) (U.obj w),
      U.Back f ∧ (fun p => U.F.put w (f p)) = x

end Studio

end OAI.NumberTheory.Langlands.HeckeLFunctions
