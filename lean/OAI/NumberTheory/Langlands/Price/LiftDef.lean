module

public import OAI.NumberTheory.Langlands.Price.RelationDef
public import OAI.NumberTheory.Langlands.Price.MapBounded
public import OAI.NumberTheory.Langlands.Price.Distance
public import OAI.NumberTheory.Langlands.IsCharge

/-!
# Price operators

An operator on complete prices plus its action on charges. Example:
passing from a coefficient category to a price on a projective probe
category, at a fixed probe parameter.

These operators can be composed freely. We target a frame change on
an operator, or nested sequence of changes via this composition,
compatible with functors (including display and fixed-input product functors).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory

/-- Complete prices. -/
abbrev Com (C : TriCat.{0}) := {P : Price C // P.Complete}

/-- A price operator. For convenience we include in the data a
linear extension to *all* complex-valued functions on objects. -/
@[ext] structure Lift (C D : TriCat.{0}) where
  lin : (C → ℂ) →ₗ[ℂ] (D → ℂ)
  isCharge ⦃W⦄ : IsCharge W → IsCharge (lin W)
  run : Com C → Com D
  continuous : Continuous run
  charge (P) : (run P).1.Z = lin P.1.Z

namespace Lift

variable {C D E C' D' : TriCat.{0}}

def id (C : TriCat.{0}) : Lift C C where
  lin := LinearMap.id
  isCharge _ w := w
  run P := P
  continuous := continuous_id
  charge _ := rfl

def comp (U : Lift D E) (T : Lift C D) : Lift C E where
  lin := U.lin.comp T.lin
  isCharge _ w := U.isCharge (T.isCharge w)
  run P := U.run (T.run P)
  continuous := U.continuous.comp T.continuous
  charge P := by rw [U.charge, T.charge]; rfl

/-- Functoriality square. -/
structure Respects (T : Lift C D) (T' : Lift C' D') (f : C ⥤ C') (g : D ⥤ D') : Prop where
  source : TriCat.Exact f
  target : TriCat.Exact g
  lin ⦃W⦄ : IsCharge W → T.lin (W ∘ f.obj) = (T'.lin W) ∘ g.obj
  mapBounded (P : Com C) (P' : Com C') :
    P.1.MapBounded P'.1 f → (T.run P).1.MapBounded (T'.run P').1 g
  high (P : Com C) (P' : Com C') ⦃d⦄ :
    P.1.MapBounded P'.1 f → P.1.SendsHigh P'.1 f d → (T.run P).1.SendsHigh (T'.run P').1 g d
  low (P : Com C) (P' : Com C') ⦃d⦄ :
    P.1.MapBounded P'.1 f → P.1.SendsLow P'.1 f d → (T.run P).1.SendsLow (T'.run P').1 g d

lemma respects_id {f : C ⥤ C'} (e : TriCat.Exact f) : (id C).Respects (id C') f f :=
  ⟨e,e,fun _ _ => rfl, fun _ _ h => h, fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩

variable {E' : TriCat.{0}} {T : Lift C D} {T' : Lift C' D'} {U : Lift D E} {U' : Lift D' E'}
  {f : C ⥤ C'} {g : D ⥤ D'} {h : E ⥤ E'}

lemma Respects.comp (u : U.Respects U' g h) (t : T.Respects T' f g) :
    (U.comp T).Respects (U'.comp T') f h where
  source := t.source
  target := u.target
  lin W w := by
    change U.lin (T.lin _) = _
    rw [t.lin w, u.lin (T'.isCharge w)]
    rfl
  mapBounded _ _ b := u.mapBounded _ _ (t.mapBounded _ _ b)
  high _ _ _ b d := u.high _ _ (t.mapBounded _ _ b) (t.high _ _ b d)
  low _ _ _ b d := u.low _ _ (t.mapBounded _ _ b) (t.low _ _ b d)

open Filter Topology

variable {S : Type*} [TopologicalSpace S]

/-- Joint continuity of operators over parameters. -/
def VariesOn (p : S → Lift C D) (s : Set S) : Prop :=
  ContinuousOn (fun x : S × Com C => (p x.1).run x.2) (Prod.fst ⁻¹' s)

lemma variesOn_const (T : Lift C D) (s : Set S) : VariesOn (fun _ => T) s :=
  (T.continuous.comp continuous_snd).continuousOn

variable {p : S → Lift C D} {q : S → Lift D E} {s : Set S}

lemma VariesOn.eval {B : Type*} [TopologicalSpace B] {x : B → S} {a : B → Com C} {b : Set B}
    (hp : VariesOn p s) (hx : ContinuousOn x b) (ha : ContinuousOn a b) (m : Set.MapsTo x b s) :
    ContinuousOn (fun i => (p (x i)).run (a i)) b :=
  (show ContinuousOn _ _ from hp).comp (hx.prodMk ha) m

lemma VariesOn.run (hp : VariesOn p s) {a : S → Com C} (ha : ContinuousOn a s) :
    ContinuousOn (fun i => (p i).run (a i)) s :=
  hp.eval continuousOn_id ha (fun _ h => h)

lemma VariesOn.comp (hq : VariesOn q s) (hp : VariesOn p s) :
    VariesOn (fun x => (q x).comp (p x)) s :=
  hq.eval continuous_fst.continuousOn hp (fun _ h => h)

end Lift
end OAI.NumberTheory.Langlands.Price
