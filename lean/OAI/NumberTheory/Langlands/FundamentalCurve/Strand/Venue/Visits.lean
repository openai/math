module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Divisors
public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.Polar

/-! Realizing length and profile data via any map into an arithmetic. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

abbrev baseMap (L : T.Level) : Map L.H B.R := (realizer L).toMap

open Filter Topology

variable (D : Venue L)

/-- Degrees given by lengths. -/
structure Bills : Prop where
  mass_lim {f P} : D.Represents f P →
    Tendsto (fun n => (f n).mass) atTop (𝓝 (∫ x, P x ∂eta L))
  bill_lim {f P} : D.Represents f P → ∀ M,
    Integrable (fun x => D.trace x M (P x)) (eta L) ∧
    Tendsto (fun n => (f n).bill M) atTop (𝓝 (∫ x, D.trace x M (P x) ∂eta L))

variable {S : Arith} (i : Map L.H S)

/-- A cell place realizing the lengths. -/
structure Visit (V : Set L.Pt) (v : S.Place) (r : v.Eval → L.Pt) : Prop where
  cell : Cell V
  weight : ENNReal.ofReal v.weight = eta L V
  cont : Continuous r
  onto : range r = closure V
  law : (ENNReal.ofReal v.weight • v.law).map r = (eta L).restrict V
  tangent (e X) : r e X = e.slope (i.c X) 0
  read (e X s) : D.trace (r e) X s = e.trace (i.c X) s

/-- Ideal realized by a profile is Δ-limit along any representatives. -/
def Tends (P : L.Pt → ℝ) (I : S.Ideal) : Prop :=
  ∀ ⦃f g⦄, D.Represents f P → Gauge.TakenSeq i.c f g →
    Gauge.Equivalent g (fun _ => .ofIdeal I)

@[no_expose] def ideal (P : L.Pt → ℝ) : S.Ideal :=
  Classical.epsilon (D.Tends i P)

lemma ideal_spec {P} (h : ∃ I, D.Tends i P I) : D.Tends i P (D.ideal i P) :=
  Classical.epsilon_spec h

structure Ideals : Prop extends IdealLaw (eta L) (D.ideal i) where
  takes : Gauge.Takes i.c
  limit {P} : InCone (eta L) P → ∀ I, D.Tends i P I ↔ D.ideal i P = I
  depth {P V v r} : InCone (eta L) P → D.Visit i V v r →
    ∀ᵐ e ∂v.law,
      e.loss (D.ideal i P).quot = ENNReal.ofReal (P (r e))

  order {P Q} : InCone (eta L) P → InCone (eta L) Q →
    ((D.ideal i P).sub ≤ (D.ideal i Q).sub ↔ Q ≤ᵐ[eta L] P)
  sup {P Q} : InCone (eta L) P → InCone (eta L) Q →
    InCone (eta L) (P ⊔ Q) ∧
    (D.ideal i (P ⊔ Q)).sub = (D.ideal i P).sub ⊓ (D.ideal i Q).sub
  inf {P Q} : InCone (eta L) P → InCone (eta L) Q →
    InCone (eta L) (P ⊓ Q) ∧
    (D.ideal i (P ⊓ Q)).sub = (D.ideal i P).sub ⊔ (D.ideal i Q).sub
  shift {V v r t} : D.Visit i V v r → 0 ≤ t →
    InCone (eta L) (V.indicator fun _ => t) ∧
    (D.ideal i (V.indicator fun _ => t)).form = v.path (-t)
  integral {P} : InCone (eta L) P → ∀ M,
    Integrable (fun x => D.trace x M (P x)) (eta L) ∧
    S.deg (i.c M ⊗ₒ (D.ideal i P).quot) =
      ∫ x, D.trace x M (P x) ∂eta L

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
