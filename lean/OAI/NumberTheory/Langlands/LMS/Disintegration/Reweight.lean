module

public import OAI.NumberTheory.Langlands.LMS.AggregateAPI
public import OAI.NumberTheory.Langlands.LMS.Disintegration.Geometry

/-!
# Changing probability measure on a disintegration

`exists_weight_map` applies in particular to conditioning on a positive-measure event.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LMS

open MeasureTheory Filter

namespace Disintegration

open scoped NNReal
universe u v

variable {C : Ac} [Tensor C] [Rows C] {Ω : Type*} [MeasurableSpace Ω]
  {S : LMS C} {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Ω → LMS C}
  (d : Disintegration S μ L) {A : Row C} {x y : S A} {f g : (i : Ω) → L i A}

lemma aggregateInputs : AggregateInputs μ L (fun _ f => d.Represents f) where
  zero A := (d.rel_zero A).represents
  shift := by rintro A f ⟨x, hx⟩ t; exact (hx.shift t).represents
  act := by rintro A B e f ⟨x, hx⟩; exact (hx.act e).represents
  sum := by rintro A B h f g ⟨x, hx⟩ ⟨y, hy⟩; exact (hx.sum hy h).represents
  mul := by rintro A B f g ⟨x, hx⟩ ⟨y, hy⟩; exact (hx.mul hy).represents
  integrable_dist_sq := by
    rintro A f g ⟨x, hx⟩ ⟨y, hy⟩
    exact hx.integrable_dist_sq hy

variable {T : LMS C} {ν : Measure Ω} [IsProbabilityMeasure ν]

/-- Map induced by a change of measure on a disintegration. -/
structure WeightMap (d : Disintegration S μ L) (d' : Disintegration T ν L) where
  toFun {A : Row C} : S A → T A
  ac : ν ≪ μ
  rel {A : Row C} (x : S A) : d'.Rel (toFun x) (d.rep x)

theorem exists_weight_map {C : Ac.{max u v}} [Tensor C] [Rows C] [HaveAggregation.{u,v}]
    {Ω : Type v} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {S : LMS C} {L : Ω → LMS C}
    (d : Disintegration S μ L) {c : ℝ≥0} (h : ν ≤ c • μ) :
    ∃ (T : LMS C) (d' : Disintegration T ν L), Nonempty (d.WeightMap d') := by
  have hν : AggregateInputs ν L (fun _ f => d.Represents f) :=
    { d.aggregateInputs with
      integrable_dist_sq := fun hf hg =>
        (d.aggregateInputs.integrable_dist_sq hf hg).smul_measure_nnreal.mono_measure h }
  obtain ⟨T, d', hd⟩ := exists_aggregate hν
  refine ⟨T, d', ⟨fun x => d'.lift (d.rep x), ?_, ?_⟩⟩
  · refine (Measure.absolutelyContinuous_of_le h).trans ?_
    intro s hs
    simp [Measure.smul_apply, hs]
  · exact fun x => (hd (d.rel_rep x).represents).rel_lift

namespace WeightMap
variable {d} {d' : Disintegration T ν L}

instance : CoeFun (WeightMap d d') (fun _ => ∀ {A : Row C}, S A → T A) := ⟨toFun⟩

variable (w : WeightMap d d')

lemma map_rel (hx : d.Rel x f) : d'.Rel (w x) f :=
  (w.rel x).congr (w.ac.ae_le hx)

lemma map_zero (A : Row C) : w (0 : S A) = 0 :=
  (w.map_rel (d.rel_zero A)).uniq (d'.rel_zero A)

lemma map_act {B} (e : Row.Iso A B) (x : S A) :
    w (S.act e x) = T.act e (w x) :=
  (w.map_rel ((d.rel_rep x).act e)).uniq ((w.rel x).act e)

lemma map_shift (x : S A) (r : ℝ) : w (shift x r) = shift (w x) r :=
  (w.map_rel ((d.rel_rep x).shift r)).uniq ((w.rel x).shift r)

lemma map_sum {B} (h : Row.Same A B) (x : S A) (y : S B) :
    w (S.sum h x y) = T.sum h (w x) (w y) :=
  (w.map_rel ((d.rel_rep x).sum (d.rel_rep y) h)).uniq ((w.rel x).sum (w.rel y) h)

lemma map_mul {B} (x : S A) (y : S B) :
    w (S.mul x y) = T.mul (w x) (w y) :=
  (w.map_rel ((d.rel_rep x).mul (d.rel_rep y))).uniq ((w.rel x).mul (w.rel y))

lemma map_sup (x y : S A) : w (x ⊔ y) = w x ⊔ w y :=
  (w.map_rel ((d.rel_rep x).sup (d.rel_rep y))).uniq ((w.rel x).sup (w.rel y))

lemma map_inf (x y : S A) : w (x ⊓ y) = w x ⊓ w y :=
  (w.map_rel ((d.rel_rep x).inf (d.rel_rep y))).uniq ((w.rel x).inf (w.rel y))

lemma map_interp (x y : S A) (t : ℝ) : w (interp x y t) = interp (w x) (w y) t :=
  (w.map_rel ((d.rel_rep x).interp (d.rel_rep y) t)).uniq ((w.rel x).interp (w.rel y) t)

lemma map_dilate [S.Cone] [T.Cone] [∀ i, (L i).Cone] (x : S A) (r : ℝ) :
    w (dilate r x) = dilate r (w x) :=
  (w.map_rel ((d.rel_rep x).dilate r)).uniq ((w.rel x).dilate r)

lemma dist_sq_le {c : ℝ≥0} (h : ν ≤ c • μ) (x y : S A) :
    dist (w x) (w y) ^ 2 ≤ c * dist x y ^ 2 := by
  rw [← (w.rel x).integral_dist_sq (w.rel y), ← d.integral_dist_sq]
  have hi := (d.integrable_dist_sq x y).smul_measure_nnreal (c := c)
  simpa [NNReal.smul_def] using integral_mono_measure h (.of_forall fun _ => sq_nonneg _) hi

end WeightMap
end Disintegration
end OAI.NumberTheory.Langlands.LMS
