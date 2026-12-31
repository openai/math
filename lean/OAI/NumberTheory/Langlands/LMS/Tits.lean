module

public import OAI.NumberTheory.Langlands.LMS.TitsAPI
public import OAI.NumberTheory.Langlands.LMS.Disintegration.Reweight
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Tits disintegration

P1 realization Q (Rays disintegration), P7.

For a disintegration `d` on `S`, passing to directions induces a disintegration.
Characterization: related iff related on each time slice. Also saturation: a family
of sample directions is represented iff represented on each time slice.

The averaged Busemann charge formula is included. Reweighting is compatible, so e.g.
directions on a reweighted system can be used to compute charges conditioned on a
positive-probability event (given systems for the reweighting and for their directions).

`HaveTitsDisintegration` asserts this existence unconditionally (given choices of
Tits systems); privately import `OAI.NumberTheory.Langlands.LMS.CloseTits` for proof.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LMS

open MeasureTheory _root_.Filter

universe u v

variable {C : Ac.{u}} [Tensor C] [Rows C] {Ω : Type v} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {S : LMS C} {L : Ω → LMS C}

/-- Disintegration on directions compatible with evaluation; includes saturation. -/
structure TitsDisintegration (d : Disintegration S μ L)
    (T : S.TitsSystem) (l : (i : Ω) → (L i).TitsSystem)
    extends Disintegration T.space μ (fun i => (l i).space) where
  rel_iff {A} (x : T.space A) (f : (i : Ω) → (l i).space A) :
    toDisintegration.Rel x f ↔ ∀ t : ℝ, d.Rel (T.solar (dilate t x))
      (fun i => (l i).solar (dilate t (f i)))
  represents_iff {A} (f : (i : Ω) → (l i).space A) :
    toDisintegration.Represents f ↔ ∀ t : ℝ, d.Represents
      (fun i => (l i).solar (dilate t (f i)))
  avg_J {A} (x : T.space A) (y : S A) :
    Average μ (T.solar.J x y)
      (fun i => (l i).solar.J (rep x i) (d.rep y i))

class HaveTitsDisintegration : Prop where
  exists_tits_disintegration
    {C : Ac.{u}} [Tensor C] [Rows C] {Ω : Type v} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : LMS C} {L : Ω → LMS C}
    (d : Disintegration S μ L)
    (T : S.TitsSystem) (l : (i : Ω) → (L i).TitsSystem) :
    Nonempty (TitsDisintegration d T l)

export HaveTitsDisintegration (exists_tits_disintegration)

namespace TitsDisintegration

variable {d : Disintegration S μ L} {T : S.TitsSystem} {l : (i : Ω) → (L i).TitsSystem}
  (D : TitsDisintegration d T l) {A : Row C}

lemma solar_rel {x : T.space A} {f : (i : Ω) → (l i).space A}
    (hx : D.Rel x f) : d.Rel (T.solar x) (fun i => (l i).solar (f i)) := by
  simpa only [one_dilate] using ((D.rel_iff x f).mp hx 1)

lemma rel_solar (x : T.space A) :
    d.Rel (T.solar x) (fun i => (l i).solar (D.rep x i)) :=
  D.solar_rel (D.rel_rep x)

lemma avg_J_rel {x : T.space A} {y : S A}
    {f : (i : Ω) → (l i).space A} {g : (i : Ω) → L i A}
    (hx : D.Rel x f) (hy : d.Rel y g) :
    Average μ (T.solar.J x y) (fun i => (l i).solar.J (f i) (g i)) := by
  apply (D.avg_J x y).congr
  unfold Disintegration.Rel at hx hy
  filter_upwards [hx, hy] with i hi hi'
  rw [hi, hi']

variable {ν : Measure Ω} [IsProbabilityMeasure ν]
  {S' : LMS C} {d' : Disintegration S' ν L}
  {T' : S'.TitsSystem}
  (D' : TitsDisintegration d' T' l) (w : d.WeightMap d')

/-- The induced change-of-weight map on directions. -/
noncomputable def weightMap :
    D.WeightMap D'.toDisintegration where
  toFun x := D'.lift (D.rep x)
  ac := w.ac
  rel x := by
    apply Disintegration.Represents.rel_lift
    rw [D'.represents_iff]
    intro t
    exact (w.map_rel ((D.rel_iff ..).mp (D.rel_rep x) t)).represents

theorem solar_weightMap (x : T.space A) :
    T'.solar (D.weightMap D' w x) = w (T.solar x) :=
  (D'.solar_rel ((D.weightMap D' w).rel x)).uniq (w.map_rel (D.rel_solar x))

end TitsDisintegration

end OAI.NumberTheory.Langlands.LMS
