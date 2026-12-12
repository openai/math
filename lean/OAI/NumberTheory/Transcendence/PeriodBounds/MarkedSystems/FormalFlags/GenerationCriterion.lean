module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.SpreadGeneration
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.ArcMotion

/-!
# Calibration of generation by flags

To accompany L19542–61. Closure by the rules on slots, leastness, and
refining constructions themselves. In particular, specializations are
simultaneous: finite constructions on a common sprig (also see ArcRefinementLaws).

Adapts the shape in ModuleFlag to slots (multiple possible sum outputs). In
ArcPresentationMap we restate pull/sum; we record the immediate compatibility for
maps as well.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open FormalFlags Filter
open scoped PowerSeries LaurentSeries _root_.Topology

namespace Slot

variable {K : IntermediateField ℚ ℂ}

/-- Rules on the category itself. -/
structure LRules (liberal : Bool)
    (P : ∀ {n : Type} [DecidableEq n] [Fintype n], Slot 2 K n → ModuleFlag K⸨X⸩ n → Prop) :
    Prop where
  seed {n : Type} [DecidableEq n] [Fintype n] {X : Slot 2 K n} {F} :
    X.IsSeed liberal F → P X F
  plus {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
      {X : Slot 2 K m} {Y : Slot 2 K n} {Z : Slot 2 K (m ⊕ n)} {F G} :
    X.IsSum Y Z → P X F → P Y G → P Z (F.plus G)
  comap {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
      {X : Slot 2 K m} {Y : Slot 2 K n} {A G} :
    X.Map Y A → Function.Injective A.mulVec → P Y G → P X (G.comap (castL A))
  map {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
      {X : Slot 2 K m} {Y : Slot 2 K n} {A F} :
    X.Map Y A → Function.Surjective A.mulVec → P X F → P Y (F.map (castL A))

/-- Center-stage rules. -/
structure KRules (liberal : Bool)
    (P : ∀ {n : Type} [DecidableEq n] [Fintype n], Slot 2 K n → ModuleFlag K n → Prop) :
    Prop where
  sp {n : Type} [DecidableEq n] [Fintype n] {X : Slot 2 K n} {F} :
    X.GenL liberal F → P X F.sp
  plus {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
      {X : Slot 2 K m} {Y : Slot 2 K n} {Z : Slot 2 K (m ⊕ n)} {F G} :
    X.IsSum Y Z → P X F → P Y G → P Z (F.plus G)
  comap {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
      {X : Slot 2 K m} {Y : Slot 2 K n} {A G} :
    X.Map Y A → Function.Injective A.mulVec → P Y G → P X (G.comap A)
  map {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
      {X : Slot 2 K m} {Y : Slot 2 K n} {A F} :
    X.Map Y A → Function.Surjective A.mulVec → P X F → P Y (F.map A)

structure Least (K : IntermediateField ℚ ℂ) (liberal : Bool) : Prop where
  rulesL : LRules (K := K) liberal (fun X F => Slot.GenL liberal X F)
  rulesK : KRules (K := K) liberal (fun X F => Slot.GenK liberal X F)
  leastL
      (P : ∀ {n : Type} [DecidableEq n] [Fintype n], Slot 2 K n → ModuleFlag K⸨X⸩ n → Prop)
      (r : LRules liberal @P)
      {n : Type} [DecidableEq n] [Fintype n] {X : Slot 2 K n} {F} :
    X.GenL liberal F → P X F
  leastK
      (P : ∀ {n : Type} [DecidableEq n] [Fintype n], Slot 2 K n → ModuleFlag K n → Prop)
      (r : KRules liberal @P)
      {n : Type} [DecidableEq n] [Fintype n] {X : Slot 2 K n} {F} :
    X.GenK liberal F → P X F

end Slot

namespace PointedArc

variable {K : IntermediateField ℚ ℂ} {D D' : Desk K}

structure ArcPresentation (liberal : Bool) (S : PointedArc D) : Prop where
  presentsL {n : Type} [DecidableEq n] [Fintype n] {X : Panel 2 D n} {F} :
    S.LaurentGeneration liberal X F → X.Presented
  presentsK {n : Type} [DecidableEq n] [Fintype n] {X : Panel 2 D n} {F} :
    S.FiberGeneration liberal X F → X.Presented

/-- On refinement the sprig stage and seeds are respected (including
walks, as germs). Refinement preserves the literal trees. -/
structure ArcPresentationMap (liberal : Bool) {S : PointedArc D} {T : PointedArc D'} {h : D ≤ D'}
    (a : S.Amplifies T (Desk.arrow h)) : Prop where
  plus {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
      (X : Panel 2 D m) (Y : Panel 2 D n) :
    (X.sum Y).pull (Desk.arrow h) = (X.pull (Desk.arrow h)).sum (Y.pull (Desk.arrow h))
  sect {n : Type} [DecidableEq n] [Fintype n] (X : Panel 2 S.J n) :
    (X.pull a.g).pull T.sect = (X.pull S.sect).pull (Desk.arrow h)
  allows {n : Type} [DecidableEq n] [Fintype n] {X : Panel 2 S.J n} :
    S.Allows liberal X → T.Allows liberal (X.pull a.g)
  flag {n : Type} [DecidableEq n] [Fintype n] {X : Panel 2 S.J n} {F} :
    X.Sound → S.HasArcFlag X F → T.HasArcFlag (X.pull a.g) F
  laurentGeneration {n : Type} [DecidableEq n] [Fintype n] {X : Panel 2 D n} {F} :
    S.LaurentGeneration liberal X F → T.LaurentGeneration liberal (X.pull (Desk.arrow h)) F
  fiberGeneration {n : Type} [DecidableEq n] [Fintype n] {X : Panel 2 D n} {F} :
    S.FiberGeneration liberal X F → T.FiberGeneration liberal (X.pull (Desk.arrow h)) F
  walk : ∀ᶠ x in 𝓝 (D'.zero, (0 : ℂ)),
    a.g.lift (T.walk x.1 x.2) = S.walk ((Desk.arrow h).lift x.1) x.2

/-- Finite assembly. Even on the slots themselves: one can realize
**jointly** any finite number of conditions from the following list
(and on every desk sufficiently refined).

Thus one can apply the Limits assertion in an actual common stage;
take all flags involved in any finite construction, all desks
(including where maps are given), and sprigs for seeds. -/
structure Press (K : IntermediateField ℚ ℂ) (liberal : Bool) where
  Need : ((D : Desk K) → PointedArc D → Prop) → Prop
  lands {ι : Type} [Finite ι] {P : ι → (D : Desk K) → PointedArc D → Prop} :
    (∀ i, Need (P i)) → ∀ᶠ D in atTop, ∃ S, ∀ i, P i D S
  above (D₀ : Desk K) : Need (fun D _ => D₀ ≤ D)
  amp {D₀ : Desk K} (S : PointedArc D₀) :
    Need (fun D T => ∃ h : D₀ ≤ D, Nonempty (S.Amplifies T (Desk.arrow h)))
  laurentGeneration {n : Type} [DecidableEq n] [Fintype n] {X : Slot 2 K n} {F} :
    X.GenL liberal F → Need (fun D T => ∃ h : X.D ≤ D, T.LaurentGeneration liberal (X.on h) F)
  fiberGeneration {n : Type} [DecidableEq n] [Fintype n] {X : Slot 2 K n} {F} :
    X.GenK liberal F → Need (fun D T => ∃ h : X.D ≤ D, T.FiberGeneration liberal (X.on h) F)

end PointedArc

/-- Calibration packet. -/
class FlagMinimality : Prop where
  least (K : IntermediateField ℚ ℂ) [IsAlgClosed K] (liberal : Bool) : Slot.Least K liberal
  graft {K : IntermediateField ℚ ℂ} [IsAlgClosed K] {D : Desk K}
      (liberal : Bool) (S : PointedArc D) : S.ArcPresentation liberal
  arcPresentationMap {K : IntermediateField ℚ ℂ} [IsAlgClosed K] {D D' : Desk K}
      (liberal : Bool) {S : PointedArc D} {T : PointedArc D'} {h : D ≤ D'}
      (a : S.Amplifies T (Desk.arrow h)) :
    PointedArc.ArcPresentationMap liberal a
  map {K : IntermediateField ℚ ℂ} {D D' : Desk K} (h : D ≤ D')
      {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
      {X : Panel 2 D m} {Y : Panel 2 D n} (f : X.Map Y) :
    (f.pull (Desk.arrow h)).dR.map D'.val = f.dR.map D.val
  /-- Leaf flags give seed flags. It suffices that the center is
  identified **after** refinement, on a common Desk. -/
  identify {K : IntermediateField ℚ ℂ} [IsAlgClosed K]
      {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
      (liberal : Bool) {D D' : Desk K} {S : PointedArc D}
      {X : Panel 2 S.J m} {Y : Slot 2 K n}
      (h : D ≤ D') (k : Y.D ≤ D')
      (f : ((X.pull S.sect).pull (Desk.arrow h)).Map (Y.on k))
      {F} :
    X.Sound → X.Seeded → (liberal = false → X.Presented) →
    S.HasArcFlag X F → f.Mono → f.Epi →
      Y.IsSeed liberal (F.map (castL (f.dR.map D'.val)))
  press (K : IntermediateField ℚ ℂ) [IsAlgClosed K] (liberal : Bool) :
    Nonempty (PointedArc.Press K liberal)

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
