module

public import OAI.MeasureTheory.Langlands.MapOrZero

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Compactification.StoneCech
import OAI.MeasureTheory.Langlands.Extension
import OAI.Probability.Langlands.Orient

/-! # Coupling compact laws with mixed moment convergence -/

open MeasureTheory Topology Filter

namespace OAI.Probability.Langlands.Orient

open MeasureTheory.Langlands

variable {I X Y : Type} {α : Type*} {U : Filter I}

section Stone

abbrev Span (U : Filter I) (X : Type) :=
  {j : Ultrafilter (I × X) // Tendsto Prod.fst j.toFilter U}

lemma span_compact : CompactSpace (Span U X) := by
  have h : IsClosed {j : Ultrafilter (I × X) | Tendsto Prod.fst j.toFilter U} := by
    change IsClosed {j : Ultrafilter (I × X) | ∀ ⦃s⦄, s ∈ U → Prod.fst ⁻¹' s ∈ j}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ ultrafilter_isClosed_basic _
  exact isCompact_iff_compactSpace.mp h.isCompact

abbrev see (j : Span U X) : Filter (I × X) := j.val.toFilter

lemma reflect (S : I × X → Prop) (h : ∀ j : Span U X, ∀ᶠ z in see j, S z) :
    ∀ᶠ i in U, ∀ x, S (i, x) := by
  have t : ∀ᶠ z in comap Prod.fst U, S z :=
    mem_iff_ultrafilter.mpr fun j hj ↦ h ⟨j, map_le_iff_le_comap.mpr hj⟩
  exact (eventually_comap.mp t).mono fun i hi x ↦ hi _ rfl

lemma span_nonempty [NeBot U] [Nonempty X] : Nonempty (Span U X) := by
  by_contra! hn
  exact (reflect (X := X) (U := U) (fun _ ↦ False) (fun j ↦ isEmptyElim j)).exists.choose_spec
    Classical.ofNonempty

lemma liftSpan [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (f : I × X → Y) :
    ∃ g : C(Span U X, Y), ∀ j, Tendsto f (see j) (𝓝 (g j)) :=
  ⟨⟨_, (continuous_ultrafilter_extend f).comp continuous_subtype_val⟩, fun _ ↦
    ultrafilter_extend_eq_iff.mp rfl⟩

lemma liftSpanReal (f : I × X → ℝ) (b : ∃ r, ∀ᶠ i in U, ∀ x, |f (i, x)| ≤ r) :
    ∃ g : C(Span U X, ℝ), ∀ j, Tendsto f (see j) (𝓝 (g j)) := by
  obtain ⟨r, b⟩ := b
  have hr := le_max_right r 0
  let s := Set.Icc (-max r 0) (max r 0)
  let h (z) : s := if m : f z ∈ s then ⟨_, m⟩ else ⟨0, neg_nonpos.mpr hr, hr⟩
  obtain ⟨g, hg⟩ := liftSpan (U:=U) h
  refine ⟨⟨_, continuous_subtype_val.comp g.continuous⟩, fun j ↦ ?_⟩
  refine ((continuous_subtype_val.tendsto _).comp (hg j)).congr' ?_
  refine (j.property.eventually b).mono fun z hz ↦ ?_
  have hz' : f z ∈ s := abs_le.mp ((hz z.snd).trans (le_max_left _ _))
  simp [h, hz']

end Stone

variable [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [T2Space X]
         [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
         {μ : Measure X} {ν : Measure Y}
         [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [μ.Regular] [ν.Regular]

omit [T2Space X] [IsProbabilityMeasure ν] in
lemma marginal (p : C(X, Y))
    (h : ∀ f : C(Y, ℝ), (∫ x, f (p x) ∂μ) = ∫ y, f y ∂ν) : μ.map p = ν := by
  have : (μ.map p).InnerRegular := .map_of_continuous p.continuous
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  exact (integral_map p.continuous.aemeasurable f.continuous.aestronglyMeasurable).trans
    (h f.toContinuousMap)

noncomputable def ave (μ : Measure X) [IsProbabilityMeasure μ] : C(X, ℝ) →ₗ[ℝ] ℝ :=
  { toFun := fun f ↦ ∫ x, f x ∂μ
    map_add' := fun f g ↦ integral_add (intC f) (intC g)
    map_smul' := fun c f ↦ integral_smul c (f : X → ℝ) }

lemma couple {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    [MeasurableSpace Z] [BorelSpace Z]
    {R : Set Z} (cl : IsClosed R) (l : C(Z, X)) (r : C(Z, Y))
    (dual : ∀ (f : C(X, ℝ)) (g : C(Y, ℝ)), (∀ z ∈ R, g (r z) ≤ f (l z)) →
      (∫ y, g y ∂ν) ≤ ∫ x, f x ∂μ) :
    ∃ S ⊆ R, IsClosed S ∧ ∃ m : Measure S, m.Regular ∧ IsProbabilityMeasure m ∧ m.IsOpenPosMeasure ∧
      m.map (l.restrict S) = μ ∧ m.map (r.restrict S) = ν := by
  let L : C(X, ℝ) × C(Y, ℝ) →ₗ[ℝ] C(Z, ℝ) :=
    { toFun := fun f ↦ f.1.comp l - f.2.comp r
      map_add' := by intros; ext; simp; abel
      map_smul' := by intros; ext; simp [mul_sub] }
  let v := ave μ ∘ₗ LinearMap.fst _ _ _ - ave ν ∘ₗ LinearMap.snd _ _ _
  have hd (f) : v f = (∫ x, f.1 x ∂μ) - ∫ y, f.2 y ∂ν := rfl
  have h1 : L (1, 0) = 1 := by ext; simp [L]
  have hp (f) (h : ∀ z ∈ R, 0 ≤ L f z) : 0 ≤ v f :=
    sub_nonneg.mpr (dual _ _ fun z hz ↦ sub_nonneg.mp (h z hz))
  obtain ⟨S, sub, clS, m, reg, pr, pos, hi⟩ := extend_law L v h1 (by simp [hd]) cl hp
  have : CompactSpace S := isCompact_iff_compactSpace.mp clS.isCompact
  refine ⟨S, sub, clS, m, reg, pr, pos, marginal _ (fun f ↦ ?_), marginal _ (fun g ↦ ?_)⟩
  · simpa [L, hd] using hi (f, 0)
  · simpa [L, hd, integral_neg] using hi (0, g)

public section

structure Coupling (μ : Measure X) (ν : Measure Y)
    (U : Filter I) (p : α → I → C(X, ℝ)) (q : α → C(Y, ℝ)) where
  Ω : Type
  [top : TopologicalSpace Ω]
  [meas : MeasurableSpace Ω]
  [borel : BorelSpace Ω]
  [compact : CompactSpace Ω]
  [t2 : T2Space Ω]
  law : Measure Ω
  [prob : IsProbabilityMeasure law]
  [regular : law.Regular]
  [pos : law.IsOpenPosMeasure]
  left : C(Ω, X)
  right : C(Ω, Y)
  map_left : mapOrZero left law = μ
  map_right : mapOrZero right law = ν
  clock : Ω → Ultrafilter (I × X)
  fst : ∀ w, Tendsto Prod.fst (clock w).toFilter U
  snd : ∀ w, Tendsto Prod.snd (clock w).toFilter (𝓝 (left w))
  tendsto : ∀ w a, Tendsto (fun z ↦ p a z.1 z.2) (clock w).toFilter (𝓝 (q a (right w)))

namespace Coupling
attribute [instance] top meas borel compact t2 prob regular pos
end Coupling

theorem couple_moments [NeBot U] (p : α → I → C(X, ℝ)) (q : α → C(Y, ℝ))
    (bdd : ∀ a, ∃ r, ∀ᶠ i in U, ∀ x, |p a i x| ≤ r)
    (mom : ∀ t : List α, Tendsto (fun i ↦ ∫ x, (t.map fun a ↦ p a i x).prod ∂μ)
      U (𝓝 (∫ y, (t.map fun a ↦ q a y).prod ∂ν))) :
    Nonempty (Coupling μ ν U p q) := by
  let J := Span U X
  have := μ.nonempty_of_neZero
  have := ν.nonempty_of_neZero
  have : CompactSpace J := span_compact
  have : Nonempty J := span_nonempty
  choose g hg using fun a ↦ liftSpanReal (U:=U) (fun z : I × X ↦ p a z.1 z.2) (bdd a)
  obtain ⟨old, ho⟩ := liftSpan (U:=U) (X:=X) Prod.snd
  let c (a) : C(J ⊕ Y, ℝ) := ⟨_, (g a).continuous.sumElim (q a).continuous⟩
  have hc (t : List α) : Tendsto (fun i ↦ ∫ x, (t.map fun a ↦ p a i).prod x ∂μ)
      U (𝓝 (∫ y, (t.map c).prod (.inr y) ∂ν)) := by
    have l (s : List α) i x : (s.map fun a ↦ p a i).prod x = (s.map fun a ↦ p a i x).prod := by
      induction s with
      | nil => simp
      | cons a s ih => simp [ih]
    have r (s : List α) y : (s.map c).prod (.inr y) = (s.map fun a ↦ q a y).prod := by
      induction s with
      | nil => simp
      | cons a s ih => simp [ih]; exact .inl rfl
    simp_rw [l, r]
    exact mom t
  have cross := compare (c:=c) (p:=p) (see:=see) hg hc old ho reflect
  let R := {z : J × Y | ∀ a, g a z.1 = q a z.2}
  have cl : IsClosed R := by
    unfold R
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun a ↦ isClosed_eq ((g a).continuous.comp continuous_fst)
      ((q a).continuous.comp continuous_snd)
  let l : C(J × Y, X) := ⟨_, old.continuous.comp continuous_fst⟩
  let r : C(J × Y, Y) := ⟨_, continuous_snd⟩
  let := borel (J × Y)
  have : BorelSpace (J × Y) := ⟨rfl⟩
  obtain ⟨S, sub, clS, m, reg, prob, pos, hl, hr⟩ := couple cl l r
    (fun f h h' ↦ cross f h fun j y hxy ↦ h' (j, y) hxy)
  have : CompactSpace S := isCompact_iff_compactSpace.mp clS.isCompact
  exact ⟨{ Ω := S
           law := m
           left := l.restrict S
           right := r.restrict S
           map_left := by rw [mapOrZero_eq_map (by fun_prop)]; exact hl
           map_right := by rw [mapOrZero_eq_map (by fun_prop)]; exact hr
           clock := fun z ↦ z.val.1.val
           fst := fun z ↦ z.val.1.property
           snd := fun z ↦ ho z.val.1
           tendsto := fun z a ↦ (sub z.property a) ▸ hg a z.val.1 }⟩

end

end OAI.Probability.Langlands.Orient
