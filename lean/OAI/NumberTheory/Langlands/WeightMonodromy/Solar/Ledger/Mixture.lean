module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Ledger

/-!
# The thermal mixture over a base place
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Ledger

open Tensor Thread Bose MeasureTheory _root_.NumberField
open scoped Classical

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {f : K →+* E} {emb : ∀ v : FinPlace K, K →+* Cp v.p}
  (D : Ledger f emb)

section

variable {ι Ω : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSpace Ω]
    (w : ι → ℝ) (μ : ι → ProbabilityMeasure Ω)

/-- Use opacity to avoid expensive reductions of the sum measure. -/
opaque mixData : { ν : Measure (ι × Ω) //
    ν = ∑ i, ENNReal.ofReal (w i) • (μ i).toMeasure.map (Prod.mk i) } :=
  ⟨_, rfl⟩

def mix : Measure (ι × Ω) := (mixData w μ).val

lemma mix_prob (pos : ∀ i, 0 < w i) (total : ∑ i, w i = 1) :
    IsProbabilityMeasure (mix w μ) := by
  constructor
  rw [mix, (mixData w μ).property, Measure.finsetSum_apply]
  trans ∑ i, ENNReal.ofReal (w i)
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Measure.smul_apply, Measure.map_apply (by fun_prop) MeasurableSet.univ]
    simp
  · rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (pos i).le), total, ENNReal.ofReal_one]

lemma mix_eval (pos : ∀ i, 0 < w i) {u : ι × Ω → ℝ}
    (hu : Integrable u (mix w μ)) :
    (∀ i, Integrable (fun p => u (i,p)) (μ i)) ∧
    ∫ x, u x ∂(mix w μ) = ∑ i, w i * ∫ p, u (i,p) ∂(μ i) := by
  rw [mix, (mixData w μ).property, integrable_finsetSum_measure] at hu
  have hm (i) : Integrable u ((μ i).toMeasure.map (Prod.mk i)) :=
    (integrable_smul_measure (ENNReal.ofReal_pos.mpr (pos i)).ne' ENNReal.ofReal_ne_top).mp
      (hu i (Finset.mem_univ _))
  refine ⟨fun i => (hm i).comp_measurable (by fun_prop), ?_⟩
  rw [mix, (mixData w μ).property, integral_finsetSum_measure hu]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_smul_measure, ENNReal.toReal_ofReal (pos i).le, smul_eq_mul,
    integral_map (by fun_prop) (hm i).1]

lemma mix_norm (pos : ∀ i, 0 < w i) {u : ι × Ω → ℝ}
    (hu : Integrable u (mix w μ))
    {m : ℝ} {w' : ι → ℝ} (eq : ∀ i, m * w i = w' i) :
    (∀ i, Integrable (fun p => u (i,p)) (μ i)) ∧
    ∑ i, w' i * ∫ p, u (i,p) ∂(μ i) = m * ∫ x, u x ∂(mix w μ) := by
  obtain ⟨h,r⟩ := mix_eval w μ pos hu
  exact ⟨h, by simp only [r, Finset.mul_sum, ← mul_assoc, eq]⟩

end

variable (v : FinPlace K)

def share (t : D.Tag v) := (D.place ⟨v,t⟩).toPlace.weight / v.toPlace.weight

lemma share_pos (t : D.Tag v) : 0 < D.share v t :=
  div_pos (Place.weight_pos _) (Place.weight_pos _)

lemma total : ∑ t, D.share v t = 1 := by
  unfold share
  rw [← Finset.sum_div, D.sum v, div_self v.toPlace.weight_pos.ne']

def select (i : Index) (t : D.Tag v) (p : Price Space (Cp v.p)) :=
  if p ∈ (D.μ i ⟨v,t⟩).toMeasure.support then p else (D.ae i ⟨v,t⟩).exists.choose

lemma select_comps (i) (t : D.Tag v) (p) :
    (D.select v i t p).Compares D.H (D.g ⟨v,t⟩) (D.τ i v) := by
  apply (D.localLaw i ⟨v,t⟩).support
  unfold select
  split
  · assumption
  · exact (D.ae i ⟨v,t⟩).exists.choose_spec

abbrev discrete : MeasurableSpace (D.Tag v) := ⊤

attribute [local instance] discrete

local instance : MeasurableSingletonClass (D.Tag v) := ⟨fun _ => trivial⟩

def localThermal : Thermal (Cp v.p) where
  Tag := D.Tag v
  Sample _ := D.Tag v × Price Space (Cp v.p)
  μ i := mix (D.share v) (fun t => D.μ i ⟨v,t⟩)
  prob _ := mix_prob _ _ (D.share_pos v) (D.total v)
  tag _ := Prod.fst
  measurable_tag _ t := measurable_fst (measurableSet_singleton t)
  τ i _ := D.τ i v
  p i s := D.select v i s.1 s.2
  measurable_p i :=
    measurable_from_prod_countable_right (fun t =>
      show Measurable (D.select v i t) from
      measurable_id'.ite (show MeasurableSet (D.μ i ⟨v,t⟩).toMeasure.support from
        Measure.isClosed_support.measurableSet) measurable_const)
  side i _ := D.side i v
  law i s := (D.select_comps v i s.1 s.2).toMetricLaw

def localCast (t : D.Tag v) : 𝓞 E →+* Cp v.p := inside (D.g ⟨v,t⟩)

def localCost (s : Sheet Space (𝓞 E)) (i : Index)
    (x : (D.localThermal v).Sample i) :=
  ((D.localThermal v).p i x).cost (s.map (D.localCast v ((D.localThermal v).tag i x)))

lemma small (j : Σ v, D.Tag v) (x : 𝓞 E) :
    ‖D.g j x‖ ≤ 1 := (D.norm j x).trans_le ((D.place j).abv_int_le_one x)

lemma dom [ScoreAPI] [SheetAPI] (s : Sheet Space (𝓞 E)) (i : Index)
    (x : (D.localThermal v).Sample i) :
    D.localCost v s i x ≤ D.H.cost (s.map (algebraMap (𝓞 E) E)) := by
  rcases x with ⟨t,p⟩
  exact inside_le D.law (D.select_comps v i t p) (D.side i v)
    (fun x => (D.abs ..).trans_le (D.small _ x)) s

lemma slice {s : Sheet Space (𝓞 E)} {i : Index}
    {u : (D.localThermal v).Sample i → ℝ}
    (int : Integrable u ((D.localThermal v).μ i))
    (bound : ∀ x, D.localCost v s i x ≤ u x) :
    ∃ y : D.Tag v → Price Space (Cp v.p) → ℝ,
      (∀ t, Integrable (y t) (D.μ i ⟨v,t⟩)) ∧
      (∀ t, ∀ᵐ p ∂(D.μ i ⟨v,t⟩).toMeasure, p.Law (D.τ i v) ∧
        p.cost (s.map (D.localCast v t)) ≤ y t p) ∧
      ∑ t, (D.place ⟨v,t⟩).toPlace.weight * ∫ p, y t p ∂(D.μ i ⟨v,t⟩)
        = v.toPlace.weight * ∫ x, u x ∂((D.localThermal v).μ i) := by
  let y (t : D.Tag v) (p : Price Space (Cp v.p)) := u (t,p)
  have wt (t) : v.toPlace.weight * D.share v t = (D.place ⟨v,t⟩).toPlace.weight :=
    mul_div_cancel₀ _ v.toPlace.weight_pos.ne'
  let m (t : D.Tag v) : ProbabilityMeasure (Price Space (Cp v.p)) := D.μ i ⟨v,t⟩
  have he := mix_norm (D.share v) m (D.share_pos v) (u := u) int wt
  refine ⟨y,he.1,fun t => ?_,he.2⟩
  filter_upwards [D.ae i ⟨v,t⟩] with p hp
  refine ⟨((D.localLaw i ⟨v,t⟩).support p hp).toLaw, ?_⟩
  have h : (D.select v i t p).cost (s.map (D.localCast v t)) ≤ y t p := bound (t,p)
  rwa [select, ite_eq_left hp] at h

lemma balance [ScoreBudgetAPI] [SheetAPI] {s s' : Sheet Space (𝓞 E)}
    (t : Finset (FinPlace K)) (ne : t.Nonempty)
    (i : Index) (W : ℝ) (hW : ∑ z ∈ t, z.toPlace.weight = W)
    (st : Stamp (W*i.b) (roof E) s s' 1)
    (u : ∀ z : t, (D.localThermal z).Sample i → ℝ)
    (int : ∀ z, Integrable (u z) ((D.localThermal z).μ i))
    (bound : ∀ (z : t) x, D.localCost z s i x ≤ u z x) :
    D.H.cost (s'.map (algebraMap (𝓞 E) E)) ≤
      ↑((∑ z : t, z.val.toPlace.weight * ∫ x, u z x ∂((D.localThermal z).μ i)) / W) := by
  let J := Σ z : t, D.Tag z
  let inc (j : J) : Σ z, D.Tag z := ⟨j.1,j.2⟩
  have inj : Function.Injective inc := by
    rintro ⟨⟨z,_⟩,k⟩ ⟨⟨z',_⟩,k'⟩ h
    cases h; rfl
  have : Nonempty t := ne.to_subtype
  have : Nonempty J := ⟨⟨Classical.arbitrary _, Classical.arbitrary _⟩⟩
  choose y yi yb ye using fun z : t => D.slice z (int z) (bound z)
  have hw : (∑ j, (D.place (inc j)).toPlace.weight) = W := by
    rw [Fintype.sum_sigma]
    have e : ∑ z : t, z.val.toPlace.weight = W :=
      (Finset.sum_attach ..).trans hW
    exact (Finset.sum_congr rfl (fun z _ => D.sum z.val)).trans e

  have sum : ∑ j : J, (D.place (inc j)).toPlace.weight *
        ∫ p, y j.1 j.2 p ∂(D.μ i (inc j))
      = ∑ z : t, z.val.toPlace.weight * ∫ x, u z x ∂((D.localThermal z).μ i) := by
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl (fun z _ => ye z)
  rw [← sum]
  exact stamped_le D.law i.b_pos hw (D.inj.comp inj)
    (τ := fun j => D.τ i (inc j).1)
    (μ := fun j => D.μ i (inc j)) (f := fun j => D.g (inc j))
    (fun j => D.localLaw i (inc j)) (budget_pull (D.budget i) inj)
    (fun j x => (D.abs ..).trans (D.norm _ x))
    (fun _ => D.scale ..) st (fun j => y j.1 j.2)
    (fun j => yi j.1 j.2) (fun j => yb j.1 j.2)

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Ledger
