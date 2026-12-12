module

public import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.ThermalBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.TensorCost
import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.PlaceWeights
import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Envelope

/-!
## Making thermal prices at a finite place

* Preserve prices under completion.
* We show a short list of rules from *Arithmetic estimates* A.1 already suffices
  for being a `OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice`. Also some tools towards the analogous
  archimedean result. In particular recovering ordinary sum
  bounds from direct sum bounds.

Solution module (keep out of TR).

Following *Arithmetic estimates* §A and *p-adic Schanuel* §7.1; parts adapted from
`PeriodBounds.FieldComparison.EmbeddingLimits`,
the local weight estimates in the p-adic Schanuel proof,
`Tensor.Flat.Profile`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel ThermalPrice ExactCosts HeightBound Arith
open scoped Classical Matrix Kronecker

variable {K : Type} [Field K]
variable {I X Y Z : Type}
open Filter Topology OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue

section Dense

variable [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue K] {D : Type} [NormedField D] [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue D] [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.IsNorm D]
variable (σ : K →+* D) (dense : DenseRange σ) (iso : ∀ x, ν (σ x) = ν x) (t : ℝ)

include dense

/-- Completion preserves prices. -/
lemma clay_bijective :
    Function.Bijective (fun P : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice D t => P.restrict σ iso) := by
  constructor
  · intro P Q h
    exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.ext fun {X} _ _ L x => congrFun
      ((DenseRange.piMap (ι := X) (fun _ => dense)).equalizer
        (P.continuous L) (Q.continuous L)
        (funext fun y => congrArg (fun q : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice K t => q.ρ L y) h)) x
  intro P
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let m : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltralimitPriceModel D (fun _ => K) u := {
    R a x := Tendsto (fun n => σ (x n)) u (𝓝 a)
    total a := by
      obtain ⟨y,h,k⟩ := mem_closure_iff_seq_limit.mp (dense a)
      choose x e using h
      exact ⟨x,(k.congr (fun n => (e n).symm)).mono_left (Ultrafilter.of_le _)⟩
    zero := by simp
    one := by simp
    neg h := by simpa using h.neg
    add h g := by simpa using h.add g
    mul h g := by simpa using h.mul g
    norm := by
      intro a x h
      simpa only [← IsNorm.eq, iso] using h.norm }
  refine ⟨m.price (fun _ => P), OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.ext fun L x => ?_⟩
  have r : m.Vec (σ ∘ x) (fun _ => x) := fun _ => tendsto_const_nhds
  exact tendsto_nhds_unique (m.price_lim _ L r) tendsto_const_nhds

/-- Restriction homeomorphism. -/
def clay : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice D t ≃ₜ OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice K t :=
  (Equiv.ofBijective _ (clay_bijective σ dense iso t)).toHomeomorphOfContinuousClosed
    (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.continuous_restrict σ iso)
    (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.continuous_restrict σ iso).isClosedMap

lemma clay_apply [Finite X] [Nonempty X] (P : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice D t) (L : Layout Plane X) (x) :
    (clay σ dense iso t P).ρ L x = P.ρ L (σ ∘ x) := rfl

end Dense

/-- Monotonicity in soft-sum parameter. -/
lemma cool_more {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    [Fintype I] {y : ℝ} {x : I → ℝ} (hy : 0 ≤ y) (hx : ∀ i, 0 ≤ x i)
    (h : y ^ a⁻¹ ≤ ∑ i, x i ^ a⁻¹) :
    y ^ b⁻¹ ≤ ∑ i, x i ^ b⁻¹ := by
  have hb := ha.trans_le hab
  rw [show b⁻¹ = a⁻¹ * (a/b) by rw [← mul_div_assoc, inv_mul_cancel₀ ha.ne', one_div]]
  simp only [Real.rpow_mul hy, Real.rpow_mul (hx _)]
  exact (Real.rpow_le_rpow (Real.rpow_nonneg hy _) h (by positivity)).trans
    (ThermalPrice.Envelope.sub_sum (by positivity) ((div_le_one hb).mpr hab)
      (fun _ => Real.rpow_nonneg (hx _) _) _)

/-- From direct sum to ordinary sum by including each tensor
into a bigger space with labels, and adding by erasing labels.
Only the latter step need have a cost. -/
lemma meld
    [Fintype I] [Nonempty I] [Fintype X] [Nonempty X]
    {s : Finset Plane} {L : Layout Plane X} {q : Slip K}
    {w c : ℝ} (hw : 0 < w) (hc : 0 ≤ c)
    (nn : ∀ {Y} [Finite Y] [Nonempty Y] (N : Layout Plane Y) y, 0 ≤ q.ρ N y)
    (inc : ∀ {Y} [Fintype Y] [Nonempty Y] [DecidableEq Y]
      (N : Layout Plane Y) (f : X → Y), L.Local N f → Function.Injective f →
      ∀ x, q.ρ N ((policy K f)ᵀ *ᵥ x) ≤ q.ρ L x)
    (erase : ∀ y, q.ρ L ((policy K Prod.fst)ᵀ *ᵥ y) ≤ c * q.ρ (L.prod (sh s I)) y)
    (sum : ∀ {Y} [Finite Y] [Nonempty Y] (N : Layout Plane Y), N.supp ⊆ s →
      ∀ y : I → Y → K, OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.RespectsBlockDecomposition s N y →
      q.ρ N (∑ i, y i) ^ w⁻¹ ≤ ∑ i, q.ρ N (y i) ^ w⁻¹)
    (hL : L.supp ⊆ s) (x : I → X → K) :
    q.ρ L (∑ i, x i) ^ w⁻¹ ≤ c ^ w⁻¹ * ∑ i, q.ρ L (x i) ^ w⁻¹ := by
  let N := L.prod (sh s I)
  let f (i : I) (j : X) := (j,fun _ : s => i)
  have hl i : L.Local N (f i) := fun _ _ _ h => ⟨h,fun _ _ => rfl⟩
  have hi i : Function.Injective (f i) := fun _ _ => congrArg Prod.fst
  let y i := (policy K (f i))ᵀ *ᵥ x i
  have erase_i i : (policy K Prod.fst)ᵀ *ᵥ y i = x i := by
    have e : policy K (f i) * policy K (Prod.fst : X × (s → I) → X) = 1 := by
      ext
      simp only [Matrix.mul_apply, policy, Matrix.of_apply, ite_mul, zero_mul, one_mul]
      simp [f, Matrix.one_apply]
    unfold y
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, e, Matrix.transpose_one, Matrix.one_mulVec]
  have tag i j (h : y i j ≠ 0) : j ∈ Set.range (f i) := by
    by_contra h'
    simp only [Set.mem_range, not_exists] at h'
    exact h (by simp [y, policy, Matrix.mulVec, dotProduct, h'])
  have block : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.RespectsBlockDecomposition s N y := by
    intro a ha i j k l r hk hl
    obtain ⟨_,rfl⟩ := tag i k hk
    obtain ⟨_,rfl⟩ := tag j l hl
    exact r.2 ⟨a,ha⟩ rfl
  have hw' := (inv_pos.mpr hw).le
  have k := erase (∑ i, y i)
  rw [Matrix.mulVec_sum] at k
  simp only [erase_i] at k
  refine (Real.rpow_le_rpow (nn ..) k hw').trans ?_
  rw [Real.mul_rpow hc (nn ..)]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hc _)
  exact (sum N (supports_prod hL (sh_supp ..)) _ block).trans
    (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (nn ..) (inc N _ (hl i) (hi i) _) hw')

lemma batch_cold (B : ConicProfile K) [Finite X] [Nonempty X] {L : Layout Plane X}
    {x} {a} (h : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.TensorSupplyBound L x a) :
    B.ρ L x ≤ 2 ^ a :=
  OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.CoefficientWeight.batch_cold B.tight (h.hom B.incl.rangeRestrictField)

variable [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue K]

namespace ThermalConstraints

variable {B : ConicProfile K} {t : ℝ} {q : Slip K}
variable (h : ThermalConstraints B t q)
include h

lemma push [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {L : Layout Plane X} {N : Layout Plane Y} {f : X → Y} (hf : L.Local N f) (x) :
    q.ρ N ((policy K f)ᵀ *ᵥ x) ≤ q.ρ L x :=
  (h.kernel N L _ _).trans (mul_le_of_le_one_left (h.nn ..)
    ((mul_le_of_le_one_left (Real.rpow_nonneg (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.matrixMaxNorm_nonneg _) _)
      (cold_le_one _ (policy_transpose_pure hf))).trans
      (Real.rpow_le_one (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.matrixMaxNorm_nonneg _) (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.EntrywiseNormBound.policy f).transpose.le h.tpos.le)))

/-- Thus it already is a thermal price. -/
theorem thermal :
    ∃ P : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice K t, ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) x,
      P.ρ L x = q.ρ L x := by
  refine ⟨⟨h.tpos, q.ρ, h.nn, h.prod, ?_, ?_, h.direct⟩, fun _ _ => rfl⟩
  · intro X Y _ _ _ _ L N M a ha y
    exact (h.kernel L N M y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (batch_cold B ha) (Real.rpow_nonneg (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.matrixMaxNorm_nonneg _) _))
      (h.nn ..))
  intro X _ _ s L I _ hs hL u hu hw x
  cases nonempty_fintype X
  rcases isEmpty_or_nonempty I with hem | hne
  · simp [h.zero, Real.zero_rpow (inv_pos.mpr hu).ne']
  rw [← one_mul (∑ _, (_ : ℝ)), ← Real.one_rpow u⁻¹]
  refine meld hu zero_le_one h.nn (fun _ _ hf _ => h.push hf)
    (fun _ => (h.push (L.local_fst _) _).trans (one_mul _).ge) ?_ hL x
  intro Y _ _ N hN y block
  rcases (OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.width_nonneg s).eq_or_lt with he | hw'
  · obtain ⟨j,hj⟩ := h.peak block hs hN he.symm
    rw [hj]
    exact Finset.single_le_sum (f := fun i => q.ρ N (y i) ^ u⁻¹)
      (fun _ _ => Real.rpow_nonneg (h.nn ..) _) (Finset.mem_univ j)
  exact cool_more hw' hw (h.nn ..) (fun _ => h.nn ..) (h.direct block hs hN hw').le

end ThermalConstraints

end OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests
