module

public import OAI.NumberTheory.Langlands.TowerSpectrum
public import OAI.NumberTheory.Langlands.KernelDetermination
public import OAI.NumberTheory.Langlands.FundamentalCurve.WireClass.SubStage
public import OAI.NumberTheory.Langlands.WireSys.Action

/-!
# Point structure: also on restricted wires and at a subgroup

Statement package for fc:orb:structure in Paper 2.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith WireSys Filter Topology

namespace WireClass

variable {R : Arith} [R.NeutralTensor] (W : WireClass R) (U : R.wires.Sub)

abbrev spec := Point (W.stage U false).H

/-- This suffices for compatibility of restrictions. -/
def Commutes {W W' : WireClass R} {U V : R.wires.Sub}
    (i : Map (W.stage U false).H (W'.stage V false).H) : Prop :=
  ∀ y : Point R, (y.restrict (W'.stage V false).realize.toMap).restrict i =
    y.restrict (W.stage U false).realize.toMap

/-- Restriction identifies the two point spaces, and agrees on wire specializations.
Equivariance gives the action on restricted wires and all orbit claims by transport. -/
structure Comparison {G : Type} [Group G] [TopologicalSpace G]
    (D : R.wires.SubRightAct G) where
  e : D.Spec ≃ₜ W.spec D.sub
  commutes (x : Point R) :
    e (D.restrictSpec x) = x.restrict (W.stage D.sub false).realize.toMap
  generic (x) : (e x).IsGeneric ↔ x.IsGeneric
  action (z x X) :
    e (D.actPoint z x) X = e x ((W.translate D false z).c X)
  wsp (x : D.Pt) {X : W.N} {p : R.wires.pred (W.toN X)} :
    D.sub.mem p →
    (W.stage D.sub false).wsp (e x.toPoint) (X := X) p = D.wsp x p

structure Same {G : Type} [Group G] [TopologicalSpace G]
    (D : R.wires.SubRightAct G) : Prop where
  compare : Nonempty (W.Comparison D)
  maximal (x y : W.spec D.sub) : ¬ x.IsGeneric → x ≤ y → x = y
  ratio (x : W.spec D.sub) : ¬ x.IsGeneric → x.coord ∈ Point.ratioSet (W.stage D.sub false).H.deg
  clear (x : W.spec D.sub) : ¬ x.IsGeneric → (W.stage D.sub false).Clear x

section

variable {W} {W' : WireClass R} {G H : Type} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H]
    {D : R.wires.SubRightAct G} {E : R.wires.SubRightAct H}

theorem Comparison.restrict (e : W.Comparison D) (h : D.Separated)
    {i : Map (W.stage D.sub false).H (D.sub.horiz false).R}
    (hi : Commutes (W' := .all) (V := D.sub) i)
    (x : D.Spec) : x.restrict i = e.e x := by
  obtain ⟨y, rfl⟩ := h.lift (D.sub.horiz false).realize.toMap x
  exact (hi y).trans (e.commutes y).symm

theorem Comparison.natural [HaveRestricts] (e : W.Comparison D) (d : W'.Comparison E)
    (h : E.Separated) (le : D.sub ≤ E.sub)
    {i : Map (W.stage D.sub false).H (W'.stage E.sub false).H}
    (hi : Commutes i)
    (x : E.Spec) :
    (d.e x).restrict i = e.e (D.sub.restrictSpec E.sub x) := by
  obtain ⟨y, hy⟩ := h.lift (E.sub.horiz false).realize.toMap x
  rw [← hy, HaveRestricts.realize le, d.commutes, e.commutes]
  exact hi y

end

end WireClass

/-- At the fixed system use pure time translations.
We represent the time group as `TimeGroup Unit`. -/
abbrev Pure := TimeGroup Unit

section Subgroup

variable {B : Base} [B.R.NeutralTensor]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G]
    (m : PrimeMotion B.P G) (J : Subgroup G)

abbrev fixedSystem := m.D.fiber.fix J

/-- Thin step through subgroup colours. -/
def ThinStep (J : Subgroup G) (a : Profile G) (ε : ℝ) : Prop :=
  open Classical in
  (∀ t g, a (t,g) = if g ∈ J then a (t,1) else 0) ∧
  (∀ t, a (t,1) ≠ 0 → |t.toAdd| ≤ ε) ∧ (∀ t, a (t,1) ≤ ε)

/-- Structure claims at a fixed field, with fibers described via J.
D is the pure time action on the fixed system. -/
structure FixedStructure (D : B.R.wires.SubRightAct Pure) : Prop where
  sys : D.sub = fixedSystem m J
  action (z : Pure) {X} (p : B.R.wires.pred X) :
    D.sub.mem p → D.eval z p = m.D.eval (z.1,1) p
  structureD : D.Structured
  surj : Function.Surjective (D.sub.restrictSpec m.D.sub)
  fibers (x y : m.Spec) :
    D.sub.restrictSpec m.D.sub x = D.sub.restrictSpec m.D.sub y ↔
      ∃ g ∈ J, m.D.actPoint (1,g) x = y
  time (x : m.Spec) (z : Pure) :
    D.sub.restrictSpec m.D.sub (m.D.actPoint (z.1,1) x) =
      D.actPoint z (D.sub.restrictSpec m.D.sub x)
  restricted {t : Tape B.P (1/50)} {l : t.Label G} (full : t.Full) (ph : l.Phase m)
      (W : WireClass B.R) : W.HasTape t → W.Same D
  kernel {t : Tape B.P (1/50)} {l : t.Label G} (full : t.Full) (ph : l.Phase m)
      {a ε} (ha : ThinStep J a ε) :
    ∀ᶠ w in atTop, ∃ n : (t.T w).Neutral, D.sub.mem (X := n.inN) (l.kernel w a)
  determination {t : Tape B.P (1/50)} {l : t.Label G}
      (full : t.Full) (ph : l.Phase m) (x y : D.Pt) :
    (∀ ε : ℝ, 0 < ε → ∃ a : Profile G, 0 < a.mass ∧ ThinStep J a ε ∧
      ∃ᶠ w in atTop, ∀ n : (t.T w).Neutral,
        D.wsp x (X := n.inN) (l.kernel w a) = D.wsp y (X := n.inN) (l.kernel w a)) → x = y

end Subgroup

/-- Statement package. `HaveLieSpectrum` handles all wires at Lie levels and transitions. -/
class StructureAPI : Prop extends HaveLieSpectrum where
  /-- The compatible inclusions needed above exist. -/
  inclusion {R : Arith} [R.NeutralTensor] {W W' : WireClass R} {U V : R.wires.Sub}
      (sub : ∀ A, W.OK A → W'.OK A) (le : U ≤ V) :
    ∃ i : Map (W.stage U false).H (W'.stage V false).H, WireClass.Commutes i
  lie {B : Base} [B.R.NeutralTensor] [B.Valid]
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
      [BorelSpace G] [IsCompactLie G]
      {m : PrimeMotion B.P G} (level : m.IsLevel)
      {t : Tape B.P (1/50)} {l : t.Label G}
      (full : t.Full) (ph : l.Phase m) :
    (∀ a : Profile G, ∀ᶠ w in atTop,
      ∃ n : (t.T w).Neutral, m.D.sub.mem (X := n.inN) (l.kernel w a)) ∧
    KernelDetermination l m.sample ∧
    ∀ W : WireClass B.R, W.HasTape t → W.Same m.D
  fixed {B : Base} [B.R.NeutralTensor] [B.Valid]
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
      [BorelSpace G] [IsCompactLie G] [Finite G]
      {m : PrimeMotion B.P G} (level : m.IsLevel) (J : Subgroup G) :
    ∃ D, FixedStructure m J D

end OAI.NumberTheory.Langlands.FundamentalCurve
