module

public import OAI.NumberTheory.Langlands.LocalIwasawa
public import OAI.NumberTheory.Langlands.MGL.Ratios
public import OAI.NumberTheory.Langlands.MGL.UnipQ
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import OAI.NumberTheory.Langlands.UnitDecay
import OAI.NumberTheory.Langlands.LocalFieldTime
import OAI.NumberTheory.Langlands.Decompose
import OAI.NumberTheory.Langlands.ParabolicTop
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# A weight for integration over N\G

Any negative power of `diagWeight` is integrable on the diagonal.
Extend, after multiplying by the Borel modulus, to a weight function
on N\G by Iwasawa decomposition. This will be integrable against
invariant quotient measure.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace OAI.NumberTheory.Langlands

section Proper

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]
  {f : G → ℝ} (hf : IsProperMap f) (hm : ∀ x y, f (x*y) = f x + f y)

include hf hm

private lemma unit_bound : HasUnitBound (μ.map f) (fun t => (1+|t|)^(0:ℝ)) := by
  let S := f ⁻¹' Set.Icc (-2) 2
  have hS : IsCompact S := hf.isCompact_preimage isCompact_Icc
  refine ⟨(μ S).toReal, ENNReal.toReal_nonneg, fun t => ?_⟩
  dsimp only
  rw [Measure.map_apply hf.continuous.measurable measurableSet_Icc, Real.rpow_zero,
    mul_one, ENNReal.ofReal_toReal hS.measure_lt_top.ne]
  let A := f ⁻¹' Set.Icc (t-1) (t+1)
  change μ A ≤ _
  rcases Set.eq_empty_or_nonempty A with he | ⟨x, hx⟩
  · simp [he]
  rcases hx with ⟨hx,hx'⟩
  rw [← measure_preimage_mul μ x A]
  refine measure_mono fun y hy => ?_
  rcases hy with ⟨hy,hy'⟩
  change _ ≤ f (x*y) at hy
  change f (x*y) ≤ _ at hy'
  rw [hm] at hy hy'
  exact ⟨by linarith, by linarith⟩

/-- For a proper time homomorphism, exponential time decay is integrable. -/
lemma integrable_exp_abs_of_proper {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x => Real.exp (-ε * |f x|)) μ := by
  let g x := ε / 2 * f x
  have hg : IsProperMap g :=
    (Homeomorph.mulLeft₀ (ε/2) (by positivity)).isProperMap.comp hf
  have hm' x y : g (x*y) = g x + g y := by simp [g, hm, mul_add]
  refine Integrable.mono' (((unit_bound μ hg hm').integrable_neg_rpow
    (le_refl _) (by norm_num : (0:ℝ) + 1 < 2)).comp_measurable hg.continuous.measurable)
    (continuous_const.mul hf.continuous.abs).rexp.aestronglyMeasurable ?_
  filter_upwards with x
  have he : ε * |f x| = |g x| + |g x| := by
    rw [show g x = ε/2 * f x from rfl, abs_mul, abs_of_pos (by positivity : 0 < ε/2)]
    ring
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Function.comp_apply, Real.rpow_neg
    (by positivity), Real.rpow_two, neg_mul, he, Real.exp_neg, Real.exp_add, ← sq]
  gcongr
  linarith [Real.add_one_le_exp |g x|]

end Proper

namespace MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
  [MeasurableSpace K] [BorelSpace K]
  {n : ℕ} {ε : ℝ}

lemma integrable_max_uvol_inv_rpow (μ : Measure Kˣ) [μ.IsHaarMeasure] (hε : 0 < ε) :
    Integrable (fun x : Kˣ => max (uvol x) (uvol x)⁻¹ ^ (-ε)) μ := by
  let f x := (localTime K x).toAdd
  have hm x y : f (x*y) = f x + f y := by simp [f]
  refine (integrable_exp_abs_of_proper μ (isProperMap_localTime K) hm hε).congr ?_
  filter_upwards with x
  have he : uvol x = Real.exp (-f x) := by rw [uvol_eq_modulus, exp_neg_localTime]
  change Real.exp (-ε * |f x|) = _
  rw [he, ← Real.exp_neg (-_), neg_neg, max_comm, ← Real.exp_monotone.map_max,
    ← abs_eq_max_neg, ← Real.exp_mul, mul_comm]

lemma integrable_diagWeight_rpow (μ : Measure (Fin n → Kˣ))
    [μ.IsHaarMeasure] (hε : 0 < ε) : Integrable (fun a => diagWeight a ^ (-ε)) μ := by
  rw [μ.isMulLeftInvariant_eq_smul (Measure.pi (fun _ => Measure.haar))]
  refine Integrable.smul_measure_nnreal ?_
  refine (Integrable.fintype_prod (fun _ : Fin n =>
    integrable_max_uvol_inv_rpow (Measure.haar (G := Kˣ)) hε)).congr ?_
  filter_upwards with a
  exact Real.finsetProd_rpow _ _ (fun _ _ => (uvol_pos _).le.trans (le_max_left _ _)) _


end MGL

open Topology

/-- Product of subgroups as a quotient parametrization. -/
lemma isQuotientMap_subgroup_mul {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {P K : Subgroup G} [CompactSpace K]
    (hP : IsClosed (P : Set G))
    (h : ∀ x : G, ∃ p : P, ∃ k : K, x = p.val * k.val) :
    IsQuotientMap (fun a : P × K => a.1.val * a.2.val) := by
  let e : G × K ≃ₜ G × K :=
    { toFun := fun (x,k) => (x * k.val, k)
      invFun := fun (x,k) => (x * k.val⁻¹, k)
      left_inv := by intro; simp
      right_inv := by intro; simp }
  have hi : IsClosedEmbedding (Prod.map ((↑) : P → G) (id : K → K)) :=
    hP.isClosedEmbedding_subtypeVal.prodMap IsClosedEmbedding.id
  have hc : IsClosedMap (fun a : P × K => a.1.val * a.2.val) :=
    isClosedMap_fst_of_compactSpace.comp (e.isClosedMap.comp hi.isClosedMap)
  refine hc.isQuotientMap (by fun_prop) fun x => ?_
  obtain ⟨p,k,hx⟩ := h x
  exact ⟨(p,k), hx.symm⟩

namespace MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
  {n : ℕ}

lemma isQuotientMap_iwasawa :
    IsQuotientMap (fun p : (unip n K × (Fin n → Kˣ)) × maxK n K =>
      p.1.1.val * diag p.1.2 * p.2.val) :=
  (isQuotientMap_subgroup_mul isClosed_borel iwasawa_borel).comp
    (borelHomeomorph.symm.prodCongr (Homeomorph.refl _)).isQuotientMap

section Extend

variable {Z : Type*} (F : (Fin n → Kˣ) → Z)

/-- Extend by upper Iwasawa; meaningful for functions depending only on the
componentwise modulus. -/
def iwasawaExtend (g : MGL n K) : Z :=
  F (iwasawa g).choose_spec.choose

variable (hF : ∀ a b, (∀ i, uvol (a i) = uvol (b i)) → F a = F b)
include hF

lemma iwasawaExtend_apply (u : unip n K) (a : Fin n → Kˣ) (k : maxK n K) :
    iwasawaExtend F (u.val * diag a * k.val) = F a := by
  let g := u.val * diag a * k.val
  obtain ⟨k',hk'⟩ := (iwasawa g).choose_spec.choose_spec
  refine hF _ _ fun i => ?_
  rw [uvol_eq_modulus, uvol_eq_modulus, coe_modulus, coe_modulus]
  exact congrArg (· ^ absDegree K) (iwasawa_norm hk'.symm i)

lemma continuous_iwasawaExtend [TopologicalSpace Z] (hc : Continuous F) :
    Continuous (iwasawaExtend F) := by
  rw [isQuotientMap_iwasawa.continuous_iff]
  simp only [Function.comp_def, iwasawaExtend_apply _ hF]
  exact hc.comp continuous_fst.snd

end Extend

variable (ε : ℝ)

/-- A weight with integrable tail on N\G for ε positive. -/
def iwasawaWeight : MGL n K → ℝ :=
  iwasawaExtend fun a => borelDelta a * diagWeight a ^ (-ε)

private lemma weight_congr (a b : Fin n → Kˣ) (h : ∀ i, uvol (a i) = uvol (b i)) :
    borelDelta a * diagWeight a ^ (-ε) = borelDelta b * diagWeight b ^ (-ε) := by
  simp only [borelDelta_apply, diagWeight, h]

lemma iwasawaWeight_apply (u : unip n K) (a : Fin n → Kˣ) (k : maxK n K) :
    iwasawaWeight ε (u.val * diag a * k.val) = borelDelta a * diagWeight a ^ (-ε) :=
  iwasawaExtend_apply _ (weight_congr ε) u a k

lemma iwasawaWeight_pos (g : MGL n K) : 0 < iwasawaWeight ε g := by
  obtain ⟨u,a,k,rfl⟩ := iwasawa g
  rw [iwasawaWeight_apply]
  exact mul_pos (borelDelta_pos _) (Real.rpow_pos_of_pos (diagWeight_pos _) _)

@[fun_prop]
lemma continuous_iwasawaWeight : Continuous (iwasawaWeight (n := n) (K := K) ε) :=
  continuous_iwasawaExtend _ (weight_congr ε) (continuous_borelDelta.mul
    (continuous_diagWeight.rpow_const (fun _ => Or.inl (diagWeight_pos _).ne')))

lemma iwasawaWeight_unip (u : unip n K) (g : MGL n K) :
    iwasawaWeight ε (u.val * g) = iwasawaWeight ε g := by
  obtain ⟨v,a,k,rfl⟩ := iwasawa g
  rw [← mul_assoc, ← mul_assoc, ← Subgroup.coe_mul, iwasawaWeight_apply, iwasawaWeight_apply]

end MGL
end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.MGL

/-- Integrability on N\G (interface). -/
class IwasawaWeightIntegrable : Prop where
  integrable_iwasawaWeight {K : Type} [NontriviallyNormedField K] [LocalFld K]
      [MeasurableSpace K] [BorelSpace K] {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Integrable (iwasawaWeight ε) (unipLocalQ n K)

export IwasawaWeightIntegrable (integrable_iwasawaWeight)

end OAI.NumberTheory.Langlands.MGL
