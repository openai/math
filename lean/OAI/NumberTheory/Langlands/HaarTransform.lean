module

public import OAI.NumberTheory.Langlands.HaarBasic

/-!
# Transformations and towers of Haar quotients
-/

public section

namespace OAI.NumberTheory.Langlands

open MeasureTheory.Langlands

open _root_.MeasureTheory MeasureTheory.Measure Topology TopologicalSpace
open scoped ENNReal NNReal

variable {G H : Type*} [Group G] [Group H] [MeasurableSpace G] [MeasurableSpace H]
  {i : H →* G} {dg : Measure G} {dh : Measure H} {ν : Measure G}

section Map

variable {G' H' : Type*} [Group G'] [Group H'] [MeasurableSpace G'] [MeasurableSpace H']
  {i' : H' →* G'} {p : G → G'} {r : H → H'}

/-- Transport along an intertwining pair of maps. -/
lemma IsQHaar.map [MeasurableMul₂ G'] [SFinite dh]
    (h : IsQHaar i dh dg ν) (hi' : Measurable i')
    (hp : Measurable p) (hr : Measurable r)
    (hc : ∀ x g, p (i x * g) = i' (r x) * p g) :
    IsQHaar i' (dh.map r) (dg.map p) (ν.map p) := by
  constructor
  intro f hf
  have m : Measurable fun g ↦ f (p g) := hf.comp hp
  rw [lintegral_map hf hp, h.lintegral m, lintegral_map _ hp]
  · apply lintegral_congr
    intro g
    rw [lintegral_map _ hr]
    · simp [hc]
    · exact hf.comp (hi'.mul_const _)
  · exact Measurable.lintegral_prod_right (hf.comp ((hi'.comp measurable_snd).mul measurable_fst))

lemma IsQHaar.map_preserving [MeasurableMul₂ G'] [SFinite dh]
    (h : IsQHaar i dh dg ν) (hi' : Measurable i')
    {dg' : Measure G'} {dh' : Measure H'}
    (hp : MeasurePreserving p dg dg') (hr : MeasurePreserving r dh dh')
    (hc : ∀ x g, p (i x * g) = i' (r x) * p g) :
    IsQHaar i' dh' dg' (ν.map p) := by
  rw [← hp.map_eq, ← hr.map_eq]
  exact h.map hi' hp.measurable hr.measurable hc

end Map

/-- Tower property: if K ≤ H ≤ G, integrate K\G by K\H then H\G. -/
lemma IsQHaar.tower [MeasurableMul₂ G]
    (h : IsQHaar i dh dg ν)
    {K : Type*} [Group K] [MeasurableSpace K] {j : K →* H} {dk : Measure K}
    {σ : Measure H} [SFinite σ] [SFinite dk] (h' : IsQHaar j dk dh σ)
    (hi : Measurable i) (hj : Measurable j) :
    IsQHaar (i.comp j) dk dg ((ν.prod σ).map fun p ↦ i p.2 * p.1) := by
  constructor
  intro f hf
  have hq : Measurable (i.comp j) := hi.comp hj
  have m : Measurable fun g ↦ ∫⁻ x, f (i.comp j x * g) ∂dk :=
    Measurable.lintegral_prod_right (hf.comp ((hq.comp measurable_snd).mul measurable_fst))
  have hp : Measurable fun p : G × H ↦ i p.2 * p.1 :=
    (hi.comp measurable_snd).mul measurable_fst
  rw [lintegral_map m hp, lintegral_prod, h.lintegral hf]
  · apply lintegral_congr
    intro g
    rw [h'.lintegral]
    · simp [mul_assoc]
    · exact hf.comp (hi.mul_const _)
  · exact (m.comp hp).aemeasurable

section Prod

variable {G' H' : Type*} [Group G'] [Group H'] [MeasurableSpace G'] [MeasurableSpace H']
  {i' : H' →* G'} {dg' : Measure G'} {dh' : Measure H'} {ν' : Measure G'}
  [MeasurableMul₂ G] [MeasurableMul₂ G']

local instance : MeasurableMul₂ (G × G') :=
  ⟨((measurable_fst.comp measurable_fst).mul (measurable_fst.comp measurable_snd)).prodMk
    ((measurable_snd.comp measurable_fst).mul (measurable_snd.comp measurable_snd))⟩

lemma IsQHaar.prod [SFinite dh] [SFinite dg'] [SFinite dh'] [SFinite ν']
    (h : IsQHaar i dh dg ν) (h' : IsQHaar i' dh' dg' ν')
    (hi : Measurable i) (hi' : Measurable i') :
    IsQHaar (i.prodMap i') (dh.prod dh') (dg.prod dg') (ν.prod ν') := by
  constructor
  intro f hf
  have hip : Measurable (i.prodMap i') :=
    (hi.comp measurable_fst).prodMk (hi'.comp measurable_snd)
  have m : Measurable fun g ↦ ∫⁻ y, f (g, y) ∂dg' := Measurable.lintegral_prod_right hf
  rw [lintegral_prod _ hf.aemeasurable, h.lintegral m]
  rw [lintegral_prod]
  · apply lintegral_congr
    intro g
    calc
      _ = ∫⁻ x, ∫⁻ g', ∫⁻ x', f (i x * g, i' x' * g') ∂dh' ∂ν' ∂dh := by
        apply lintegral_congr
        intro x
        exact h'.lintegral (f := fun y ↦ f (i x * g, y))
          (hf.comp (measurable_const.prodMk measurable_id'))
      _ = _ := by
        rw [lintegral_lintegral_swap]
        · apply lintegral_congr
          intro g'
          symm
          exact lintegral_prod _ (hf.comp (hip.mul_const (g, g'))).aemeasurable
        · refine (Measurable.lintegral_prod_right ?_).aemeasurable
          exact hf.comp (((hi.mul_const g).comp (measurable_fst.comp measurable_fst)).prodMk
            ((hi'.comp measurable_snd).mul (measurable_snd.comp measurable_fst)))
  · refine (Measurable.lintegral_prod_right ?_).aemeasurable
    exact hf.comp ((hip.comp measurable_snd).mul measurable_fst)

lemma IsQHaar.prod_right [SFinite dh] [SFinite dg']
    (h : IsQHaar i dh dg ν) (hi : Measurable i) :
    IsQHaar (i.prod (1 : H →* G')) dh (dg.prod dg') (ν.prod dg') := by
  constructor
  intro f hf
  simp only [MonoidHom.prod_apply, MonoidHom.one_apply]
  have m : Measurable fun g ↦ ∫⁻ y, f (g, y) ∂dg' := Measurable.lintegral_prod_right hf
  rw [lintegral_prod _ hf.aemeasurable, h.lintegral m, lintegral_prod]
  · apply lintegral_congr
    intro g
    rw [lintegral_lintegral_swap]
    · simp
    · exact (hf.comp (((hi.comp measurable_fst).mul_const g).prodMk measurable_snd)).aemeasurable
  · refine (Measurable.lintegral_prod_right ?_).aemeasurable
    exact hf.comp (((hi.prodMk measurable_const).comp measurable_snd).mul measurable_fst)

lemma IsQHaar.prod_left [SFinite dg'] [SFinite dh'] [SFinite ν']
    (h : IsQHaar i' dh' dg' ν') (hi : Measurable i') :
    IsQHaar ((1 : H' →* G).prod i') dh' (dg.prod dg') (dg.prod ν') := by
  constructor
  intro f hf
  rw [lintegral_prod _ hf.aemeasurable, lintegral_prod]
  · apply lintegral_congr
    intro g
    rw [h.lintegral]
    · simp
    · exact hf.comp (measurable_const.prodMk measurable_id')
  · refine (Measurable.lintegral_prod_right ?_).aemeasurable
    exact hf.comp (((measurable_const.prodMk hi).comp measurable_snd).mul measurable_fst)

end Prod

variable [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [BorelSpace G]
  [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [T2Space H] [BorelSpace H]
  [IsHaarMeasure dh]

variable {E : Type*} [TopologicalSpace E] [SMul ℝ≥0 E]

/-- A scaled substitution: if p carries μ to a quotient measure for c · dg over dh. -/
lemma IsQHaar.subst_smul [ContinuousConstSMul ℝ≥0 E] (h : IsQHaar i dh dg ν)
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : X → G} {c : ℝ≥0}
    (hpμ : IsQHaar i dh (c • dg) (μ.map p))
    (hi : IsClosedEmbedding i) (hp : Measurable p)
    {f : G → E} (hf : StronglyMeasurable f) (he : QEquivariant i f) :
    IntegralEquiv μ (fun x ↦ f (p x)) ν (fun g ↦ c • f g) :=
  ((h.smul c).subst hpμ hi hp hf he).symm.trans
    (IntegralEquiv.smul_measure c hf.aestronglyMeasurable)

lemma IsQHaar.transport [ContinuousConstSMul ℝ≥0 E] (h : IsQHaar i dh dg ν)
    {G' H' : Type*} [Group G'] [Group H'] [MeasurableSpace G'] [MeasurableSpace H']
    {i' : H' →* G'} {dg' : Measure G'} {dh' : Measure H'} {ν' : Measure G'} [SFinite dh']
    (h' : IsQHaar i' dh' dg' ν')
    (hi : IsClosedEmbedding i) {p : G' → G} {r : H' → H} {a b : ℝ≥0}
    (hp : MeasurePreserving p dg' (a • dg)) (hr : MeasurePreserving r dh' (b • dh))
    (hb : b ≠ 0) (hc : ∀ x g, p (i' x * g) = i (r x) * p g)
    {f : G → E} (hf : StronglyMeasurable f) (he : QEquivariant i f) :
    IntegralEquiv ν' (fun x ↦ f (p x)) ν (fun g ↦ (a / b) • f g) := by
  refine h.subst_smul ?_ hi hp.measurable hf he
  have t := h'.map_preserving hi.continuous.measurable hp hr hc
  simpa [smul_smul, hb, div_eq_inv_mul] using t.smul_both b⁻¹

lemma IsQHaar.right [IsHaarMeasure dg] [ContinuousConstSMul ℝ≥0 E]
    (h : IsQHaar i dh dg ν) (hi : IsClosedEmbedding i)
    {f : G → E} (hf : StronglyMeasurable f) (he : QEquivariant i f) (y : G) :
    IntegralEquiv ν (fun g ↦ f (g * y)) ν (fun g ↦ modularCharacter y • f g) := by
  have hp := measurable_id'.mul_const y
  refine h.subst_smul ?_ hi hp hf he
  exact h.map_preserving hi.continuous.measurable ⟨hp, map_mul_right y⟩ (.id dh)
    (fun _ _ ↦ mul_assoc ..)

lemma IsQHaar.right_unimodular [IsHaarMeasure dg] [Unimodular G]
    (h : IsQHaar i dh dg ν) (hi : IsClosedEmbedding i)
    {f : G → E} (hf : StronglyMeasurable f) (he : QEquivariant i f) (y : G) :
    IntegralEquiv ν (fun g ↦ f (g * y)) ν f := by
  have hp : Measurable fun g ↦ g * y := measurable_id'.mul_const y
  exact (h.subst (h.map_preserving hi.continuous.measurable
    ⟨hp, by simp [map_mul_right]⟩ (.id dh) (fun _ _ ↦ mul_assoc ..)) hi hp hf he).symm

omit [IsHaarMeasure dh] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [T2Space H] [BorelSpace H] in
lemma IsQHaar.tower_subst
    {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [LocallyCompactSpace K] [SecondCountableTopology K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K]
    {j : K →* H} {dk : Measure K} [IsHaarMeasure dk]
    {σ : Measure H} [SFinite σ] {ρ : Measure G}
    (hk : IsQHaar (i.comp j) dk dg ρ) (h : IsQHaar i dh dg ν) (h' : IsQHaar j dk dh σ)
    (hc : IsClosedEmbedding (i.comp j)) (hi : Measurable i) (hj : Measurable j)
    {f : G → E} (hf : StronglyMeasurable f) (he : QEquivariant (i.comp j) f) :
    IntegralEquiv ρ f (ν.prod σ) (fun p ↦ f (i p.2 * p.1)) :=
  hk.subst (h.tower h' hi hj) hc ((hi.comp measurable_snd).mul measurable_fst) hf he

end OAI.NumberTheory.Langlands
