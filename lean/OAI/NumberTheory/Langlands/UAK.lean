module

public import OAI.NumberTheory.Langlands.SD
public import OAI.MeasureTheory.Langlands.IntegralEquiv
import OAI.NumberTheory.Langlands.HaarIwasawa

/-!
# Abstract Iwasawa integration for a semidirect parabolic

Building on the quotient Haar and semidirect integration formulas, we obtain
the full integral and the quotient-by-radical integral, with the same normalization
constant. The `IntegralEquiv` forms yield Bochner integration (and integrability
in both directions).
-/

public section

open MeasureTheory MeasureTheory.Measure Topology
open scoped ENNReal NNReal

namespace OAI.NumberTheory.Langlands

open MeasureTheory.Langlands

variable {U A K G : Type*} [Group U] [Group G]
  [TopologicalSpace U] [TopologicalSpace A] [TopologicalSpace K] [TopologicalSpace G]
  [MeasurableSpace U] [MeasurableSpace A] [MeasurableSpace K] [MeasurableSpace G]

/-- An Iwasawa integration formula with normalization constant. -/
structure IsUAK (i : U →* G) (j : A → G) (k : K → G) (δ : A → ℝ)
    (du : Measure U) (da : Measure A) (dk : Measure K) (dg : Measure G) (c : ℝ) : Prop where
  emb : IsClosedEmbedding i
  continuous_j : Continuous j
  continuous_k : Continuous k
  continuous_δ : Continuous δ
  pos (a : A) : 0 < δ a
  pos_c : 0 < c
  lintegral {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g ∂dg = ENNReal.ofReal c *
      ∫⁻ x, ∫⁻ a, ENNReal.ofReal (δ a)⁻¹ *
        ∫⁻ u, f (i u * j a * k x) ∂du ∂da ∂dk

section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma equiv_of_weight {μ : Measure X} {ν : Measure Y}
    {f : X → E} (hf : StronglyMeasurable f)
    {w : Y → ℝ} (hw : Measurable w) (hp : ∀ y, 0 < w y)
    {g : Y → E} (hg : StronglyMeasurable g)
    (h : ∀ φ : E → ℝ≥0∞, Continuous φ → (∀ (c : ℝ≥0) x, φ (c • x) = c • φ x) →
      ∫⁻ x, φ (f x) ∂μ = ∫⁻ y, ENNReal.ofReal (w y) * φ (g y) ∂ν) :
    IntegralEquiv μ f ν (fun y ↦ w y • g y) := by
  refine ⟨hf.aestronglyMeasurable, (hw.stronglyMeasurable.smul hg).aestronglyMeasurable,
    fun φ hc hs ↦ (h φ hc hs).trans (lintegral_congr fun y ↦ ?_)⟩
  have hy := hs (w y).toNNReal (g y)
  rw [NNReal.smul_def, Real.coe_toNNReal _ (hp y).le] at hy
  exact hy.symm

end

variable [IsTopologicalGroup G] [BorelSpace G]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace IsUAK

variable {i : U →* G} {j : A → G} {k : K → G} {δ : A → ℝ}
  {du : Measure U} {da : Measure A} {dk : Measure K} {dg : Measure G} {c : ℝ}
  (H : IsUAK i j k δ du da dk dg c)

include H

lemma equiv [BorelSpace U] [BorelSpace A] [BorelSpace K] [SecondCountableTopology G]
    [SFinite du] [SFinite da]
    {f : G → E} (hf : StronglyMeasurable f) :
    IntegralEquiv dg f (dk.prod (da.prod du))
      (fun p ↦ (c * (δ p.2.1)⁻¹) • f (i p.2.2 * j p.2.1 * k p.1)) := by
  have hw : Measurable (fun p : K × A × U ↦ c * (δ p.2.1)⁻¹) :=
    measurable_const.mul (H.continuous_δ.measurable.comp (measurable_fst.comp measurable_snd)).inv
  have hm : Measurable (fun p : K × A × U ↦ i p.2.2 * j p.2.1 * k p.1) :=
    ((H.emb.continuous.measurable.comp (measurable_snd.comp measurable_snd)).mul
      (H.continuous_j.measurable.comp (measurable_fst.comp measurable_snd))).mul
      (H.continuous_k.measurable.comp measurable_fst)
  refine equiv_of_weight hf hw (fun _ ↦ mul_pos H.pos_c (inv_pos.mpr (H.pos _)))
    (g := fun p ↦ f (i p.2.2 * j p.2.1 * k p.1)) (hf.comp_measurable hm) ?_
  intro φ hc _
  have ht : Measurable (fun g ↦ φ (f g)) := (hc.comp_stronglyMeasurable hf).measurable
  rw [H.lintegral ht, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_prod]
  swap
  · exact (hw.ennreal_ofReal.mul (ht.comp hm)).aemeasurable
  refine lintegral_congr fun x ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_prod]
  swap
  · exact ((hw.ennreal_ofReal.mul (ht.comp hm)).comp (measurable_prodMk_left (x := x))).aemeasurable
  exact lintegral_congr fun a ↦ by
    rw [← mul_assoc, ← ENNReal.ofReal_mul H.pos_c.le,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

variable [IsTopologicalGroup U] [LocallyCompactSpace U] [T2Space U]
  [SecondCountableTopology U] [BorelSpace U]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [IsHaarMeasure du] {ν : Measure G}

lemma lintegral_quot (hq : IsQHaar i du dg ν) {f : G → ℝ≥0∞} (hf : Measurable f)
    (he : QEquivariant i f) :
    ∫⁻ g, f g ∂ν = ENNReal.ofReal c *
      ∫⁻ x, ∫⁻ a, ENNReal.ofReal (δ a)⁻¹ * f (j a * k x) ∂da ∂dk := by
  obtain ⟨b, hb, e⟩ := exists_eq_fiber H.emb du hf he
  simp_rw [e]
  rw [← hq.lintegral hb, H.lintegral hb]
  simp only [mul_assoc]

lemma equiv_quot [BorelSpace A] [BorelSpace K] [SFinite da]
    (hq : IsQHaar i du dg ν) {f : G → E} (hf : StronglyMeasurable f)
    (he : QEquivariant i f) :
    IntegralEquiv ν f (dk.prod da)
      (fun p ↦ (c * (δ p.2)⁻¹) • f (j p.2 * k p.1)) := by
  have hw : Measurable (fun p : K × A ↦ c * (δ p.2)⁻¹) :=
    measurable_const.mul (H.continuous_δ.measurable.comp measurable_snd).inv
  have hm : Measurable (fun p : K × A ↦ j p.2 * k p.1) :=
    (H.continuous_j.measurable.comp measurable_snd).mul
      (H.continuous_k.measurable.comp measurable_fst)
  refine equiv_of_weight hf hw (fun _ ↦ mul_pos H.pos_c (inv_pos.mpr (H.pos _)))
    (g := fun p ↦ f (j p.2 * k p.1)) (hf.comp_measurable hm) ?_
  intro φ hc hs
  have ht : Measurable (fun g ↦ φ (f g)) := (hc.comp_stronglyMeasurable hf).measurable
  rw [H.lintegral_quot hq ht (fun u g ↦ by rw [he, hs]),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_prod]
  swap
  · exact (hw.ennreal_ofReal.mul (ht.comp hm)).aemeasurable
  exact lintegral_congr fun x ↦ by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun a ↦ by rw [← mul_assoc, ← ENNReal.ofReal_mul H.pos_c.le]

end IsUAK

namespace SD

variable [Group A]
  {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [MeasurableSpace P] [BorelSpace P]
  [IsTopologicalGroup U] [IsTopologicalGroup A] [BorelSpace U] [BorelSpace A] [BorelSpace K]
  [LocallyCompactSpace P] [SecondCountableTopology P] [T2Space P]
  [LocallyCompactSpace U] [SecondCountableTopology U] [T2Space U]
  [T2Space A]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  (S : SD U A P) {i : P →* G}

omit [T2Space P]
  [LocallyCompactSpace G] [T2Space G] in
lemma exists_isUAK_of_q
    (hi : IsClosedEmbedding i) {k : K → G} (hk : Continuous k)
    {du : Measure U} [IsHaarMeasure du] {δ : A → ℝ} (hc : Continuous δ)
    (hj : ∀ a, HasJacobian du du (S.act a) (δ a)) (da : Measure A) [IsHaarMeasure da]
    (dk : Measure K) (dg : Measure G)
    (h : ∃ d : ℝ≥0, 0 < d ∧ IsQHaar i (S.haar du da) (d • dg) (dk.map k)) :
    ∃ c, IsUAK (i.comp S.i) (i ∘ S.j) k δ du da dk dg c := by
  obtain ⟨d, hd, hq⟩ := h
  refine ⟨(d : ℝ)⁻¹, hi.comp ?_, hi.continuous.comp S.continuous_j, hk, hc,
    fun a ↦ (hj a).pos, inv_pos.mpr hd, ?_⟩
  · have he (u) : S.i u = S.equiv (u, 1) := by rw [S.eq_mul]; simp
    change IsClosedEmbedding S.i
    rw [funext he]
    exact S.equiv.isClosedEmbedding.comp (Function.LeftInverse.isClosedEmbedding
      (fun _ ↦ rfl) continuous_fst (continuous_id.prodMk continuous_const))
  intro f hf
  have e : ∫⁻ g, f g ∂dg = ENNReal.ofReal (d : ℝ)⁻¹ * ∫⁻ g, f g ∂(d • dg) := by
    rw [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, ← mul_assoc,
      ENNReal.ofReal_inv_of_pos (NNReal.coe_pos.mpr hd), ENNReal.ofReal_coe_nnreal,
      ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hd.ne') ENNReal.coe_ne_top, one_mul]
  have hm : Measurable (fun g ↦ ∫⁻ p, f (i p * g) ∂(S.haar du da)) :=
    Measurable.lintegral_prod_right (hf.comp
      ((hi.continuous.measurable.comp measurable_snd).mul measurable_fst))
  rw [e, hq.lintegral hf, lintegral_map hm hk.measurable]
  refine congrArg (_ * ·) (lintegral_congr fun x ↦ ?_)
  have ht : Measurable (fun p ↦ f (i p * k x)) :=
    hf.comp (hi.continuous.measurable.mul_const _)
  rw [S.lintegral_haar du da hj ht]
  simp only [map_mul, MonoidHom.comp_apply, Function.comp_apply]

lemma exists_isUAK_compact [Group K] [IsTopologicalGroup K]
    [CompactSpace K] [SecondCountableTopology K] [T2Space K]
    (hi : IsClosedEmbedding i) {k : K →* G} (hk : Continuous k)
    (hs : ∀ g, ∃ p x, g = i p * k x)
    {du : Measure U} [IsHaarMeasure du] {δ : A → ℝ} (hc : Continuous δ)
    (hj : ∀ a, HasJacobian du du (S.act a) (δ a))
    (da : Measure A) [IsHaarMeasure da] (dk : Measure K) [IsHaarMeasure dk]
    (dg : Measure G) [IsHaarMeasure dg] :
    ∃ c, IsUAK (i.comp S.i) (i ∘ S.j) k δ du da dk dg c :=
  S.exists_isUAK_of_q hi hk hc hj da dk dg
    (exists_isQHaar_compact dg _ dk hi hk hs)

end SD

end OAI.NumberTheory.Langlands
