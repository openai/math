module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Detection.API
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Dock.Trigger
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveShadow
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.LambdaRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowTransition
public import OAI.NumberTheory.Langlands.FundamentalCurve.GameLevelAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointCore
import OAI.NumberTheory.Langlands.HeckeLFunctions.Detection.Loss
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagGraph
import OAI.NumberTheory.Langlands.LWireBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Bounds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain
import OAI.NumberTheory.Langlands.TensorScalar

/-!
# Docking the full level
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Detection

open FundamentalCurve Shadow Pairing Forms Scope Tower ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  [SecondCountableTopology T.K]

section
variable (L : T.Level) (H : Harmonic L.ground.K)

abbrev dress : B.R.view.Dress L.arena B.k where
  scalar := L.wires.scalar
  score := L.wires.score
  rank_eq _ := rfl

abbrev studio [L.Supply] : Studio B.R.view B.k where
  G := L.ground
  A := L.arena
  d := dress L
  D := L.denoms
  pool := B.pool
  m := B.model
  F := L.frame
  stable := L.stable
  s := L.score
  H := H
  stage := L.game.stage
  bg_subst := L.game.bg_subst
  depth := L.game.depth
  Denom := L.game.Denom

theorem studio_valid [L.Supply] [L.CoreScores] [L.Table] :
    (studio L H).Valid where
  kit := (⟨L.operators, inferInstanceAs (L.score.Play B.model)⟩ : (kit L H).Valid)
  laws := inferInstanceAs L.wires.Laws
  good := L.frame_good
  denoms := inferInstanceAs L.denoms.Laws
  rep {n} hn {w x} hx := by
    let c := ((kit L H).ord n).c
    choose f hf using fun p : c.Pose => L.frame_good.exists_put w ((L.game.stage c).valid hx p)
    refine ⟨f, (L.bg_iff (c := c) hn w f).mp ?_, funext hf⟩
    have eq : (fun p => B.put w (f p)) = x := funext hf
    rw [eq]
    exact hx

end

/-- Full level in the given tower. -/
abbrev topLevel (T : Tower B) := Level.full (T := T)

abbrev dock [(topLevel T).Supply] (H : Harmonic (topLevel T).ground.K) :
    Dock T B.k where
  U := studio (topLevel T) H
  k₀ := B.R.scalarsN.toRingHom

section
variable [ResolutionAPI false] [(topLevel T).Supply] [T.WireTransition]
  [(topLevel T).CoreScores] [(topLevel T).Table]
  [(topLevel T).ground.LambdaRules] [(topLevel T).arena.Top] [HavePointCore]

set_option backward.isDefEq.respectTransparency.types false in
theorem ready (H : Harmonic (topLevel T).ground.K) : (dock H).Ready where
  studio := studio_valid _ _
  scalar a X := (B.R.nWeakT.map_tScalar (B.R.scalarsN a) X).symm
  horizontal {X Y f} h := by
    erw [view_graph]
    exact (((topLevel T).wireRat_iff (X := X) (Y := Y) f).mp h).2
  height {X Y f} h := by
    unfold wireDeg
    erw [view_graph]
    refine (((topLevel T).wireRat_iff (X := X) (Y := Y) f).mp h).1.d_graph.trans ?_
    change (↑(_ : ℝ) : EReal) = -(↑(-_ : ℝ) : EReal)
    rw [EReal.coe_neg, neg_neg]
    rfl
  tr {X Y f} t h := by
    erw [view_graph, view_graph]
    exact ((topLevel T).arrowTr_graph (X := X) (Y := Y) (f := f) h (t,1)).symm
  strict {n X Y f} h z := by
    have a : (topLevel T).denoms.Background ((kit _ H).ord n).c (X := X) (Y := Y) f := h
    exact a.covariant.strict z
  square {n X f} h := by
    have a : (topLevel T).denoms.Background ((kit _ H).ord n).c (X := X) (Y := X) f := h
    exact a.seq a
  apart hf hg := loss (topLevel T) hf hg

end

variable (T) [(topLevel T).Supply] [Points B.k]

/-- Remaining seed requirement, to be supplied by jets. -/
def ManySeeds {H} (m : Metering (kit (topLevel T) H)) : Prop :=
  (dock H).Ready → ∀ {n}, 0 < n → (dock H).Supply m n

variable {T}

variable [ResolutionAPI false] [T.WireTransition]
    [(topLevel T).CoreScores] [(topLevel T).Table]
    [(topLevel T).ground.LambdaRules] [(topLevel T).arena.Top] [HavePointCore]
    [(topLevel T).ExtraScores] [B.Valid] [T.Valid] [Uncountable B.k]
    [Dock.Trigger] [Points.HeightAPI B.k]
    {H : Harmonic (topLevel T).ground.K}
    {m : Metering (kit (topLevel T) H)}

theorem manyPower (a : m.Anchors) (h : ManySeeds T m) :
    ∀ {n}, 0 < n → (dock H).Power m n := by
  intro n hn
  exact Dock.Trigger.detect (m := m) (ready H)
    (inferInstance : (topLevel T).score.MeanBound) a hn (h (ready H) hn)

theorem many (a : m.Anchors) (h : ManySeeds T m) : Many (topLevel T) m :=
  fun hn => (manyPower a h hn).has

end OAI.NumberTheory.Langlands.HeckeLFunctions.Detection
