module

public import OAI.NumberTheory.Langlands.MatrixGroupScale
public import OAI.NumberTheory.Langlands.MGL.BorelDelta
public import OAI.NumberTheory.Langlands.Decompose
public import OAI.NumberTheory.Langlands.UnipMeasure
public import OAI.Topology.Langlands.SubgroupSecondCountable
import OAI.NumberTheory.Langlands.ParabolicLemmas
import OAI.NumberTheory.Langlands.ModularCharacter

/-!
# Scaling of Haar on the radical by the parabolic

For conjugation by the Levi the Jacobian on unipotent Haar measure is a continuous
positive character. Thus to identify it with `delta` we need only compute on
blockwise scalars, which individually scale the unipotent coordinates.
-/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped NNReal

namespace OAI.NumberTheory.Langlands

variable {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
  {R : Type} [CommRing R]

namespace Blocks

open MGL

/-- Action of parabolic on unipotent radical. -/
def unipotentConj (g : s.parabolic R) (u : s.unipotent R) : s.unipotent R :=
  ⟨_, s.conj_mem_unipotent g.prop u.prop⟩

lemma coe_unipotentConj (g : s.parabolic R) (u : s.unipotent R) :
    (s.unipotentConj g u).val = g.val * u.val * g.val⁻¹ := rfl

lemma unipotentConj_mul (g : s.parabolic R) (u v : s.unipotent R) :
    s.unipotentConj g (u * v) = s.unipotentConj g u * s.unipotentConj g v :=
  Subtype.ext (by simp [coe_unipotentConj, mul_assoc])

lemma mul_unipotentConj (g h : s.parabolic R) (u : s.unipotent R) :
    s.unipotentConj (g * h) u = s.unipotentConj g (s.unipotentConj h u) :=
  Subtype.ext (by simp [coe_unipotentConj, mul_assoc])

lemma one_unipotentConj (u : s.unipotent R) : s.unipotentConj 1 u = u :=
  Subtype.ext (by simp [coe_unipotentConj])

lemma block_scalar (x : ι → Rˣ) :
    s.block (fun i ↦ scalar _ (x i)) = diag (x ∘ s.idx) := by
  rw [s.diag_eq_block]
  simp [Function.comp_def, diag_const]

lemma prod_Upper {M : Type*} [CommMonoid M] (f : ι → ι → M) :
    ∏ p : s.Upper, f (s.idx p.val.1) (s.idx p.val.2) =
      ∏ i, ∏ j with i < j, f i j ^ (s.size i * s.size j) := by
  rw [← Finset.prod_subtype (p := fun p : Fin n × Fin n ↦ s.idx p.1 < s.idx p.2)
    ({p | s.idx p.1 < s.idx p.2}) (by simp) (fun p ↦ f (s.idx p.1) (s.idx p.2)),
    Finset.prod_filter, Fintype.prod_prod_type]
  simp only [s.prod_coord, s.idx_coord, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_filter, ← Finset.prod_pow, ← pow_mul]
  refine Fintype.prod_congr _ _ fun i ↦ Fintype.prod_congr _ _ fun j ↦ ?_
  by_cases h : i < j <;> simp [h, Nat.mul_comm]

variable [TopologicalSpace R]

lemma delta_scalar [UnitVol R] (x : ι → Rˣ) :
    s.delta (fun i ↦ scalar _ (x i)) =
      ∏ p : s.Upper, uvol (x (s.idx p.val.1) / x (s.idx p.val.2)) := by
  rw [delta_apply, s.prod_Upper (fun i j ↦ uvol (x i / x j))]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  rw [map_div, div_pow, detNorm_scalar, detNorm_scalar,
    ← pow_mul, ← pow_mul, Nat.mul_comm]

set_option quotPrecheck false in
local notation "L" => (∀ i, MGL (s.size i) R)

lemma character_eq_of_scalar [CharactersDetermined R]
    (f : L →* ℝ≥0) (χ : L →* ℝ) (hf : Continuous f) (hc : Continuous χ)
    (hp : ∀ a, 0 < χ a)
    (hs : ∀ x : ι → Rˣ, (f (fun i ↦ scalar _ (x i)) : ℝ) = χ (fun i ↦ scalar _ (x i)))
    (a : L) : (f a : ℝ) = χ a := by
  suffices NNReal.toRealHom.toMonoidHom.comp f = χ from DFunLike.congr_fun this a
  refine MonoidHom.pi_ext fun i g ↦ ?_
  let j : MGL (s.size i) R →* L := MonoidHom.mulSingle (fun i ↦ MGL (s.size i) R) i
  have hj : Continuous j := continuous_mulSingle (A := fun i ↦ MGL (s.size i) R) i
  refine eq_of_scalar_real (f.comp j) (χ.comp j) (hf.comp hj)
    (hc.comp hj) (fun _ ↦ hp _) (fun x ↦ ?_) g
  simp only [MonoidHom.comp_apply]
  rw [show j (scalar _ x) = (fun k ↦ scalar _ ((Pi.mulSingle i x : ι → Rˣ) k)) from ?_, hs]
  funext k
  rcases eq_or_ne k i with rfl|h <;> simp [j, *]

variable [IsTopologicalRing R]

lemma continuous_unipotentConj : Continuous (Function.uncurry (s.unipotentConj (R := R))) :=
  let h := continuous_subtype_val.comp continuous_fst
  ((h.mul (continuous_subtype_val.comp continuous_snd)).mul h.inv).subtype_mk _

variable [T2Space R] [LocallyCompactSpace R] [SecondCountableTopology R]
  [MeasurableSpace R] [BorelSpace R] [UnitVol R] [IsUnitVol R]

private lemma conjugate_scalar (μ : Measure (s.unipotent R)) [IsHaarMeasure μ]
    (x : ι → Rˣ) :
    HasJacobian μ μ (s.unipotentConj (s.blockP (fun i ↦ scalar _ (x i))))
      (s.delta (fun i ↦ scalar _ (x i))) := by
  let z (p : s.Upper) := x (s.idx p.val.1) / x (s.idx p.val.2)
  let e := (s.unipotentHomeomorph (R := R)).toMeasurableEquiv
  rw [delta_scalar,
    show s.unipotentConj (s.blockP (fun i ↦ scalar _ (x i))) =
      e.symm ∘ ((fun a p ↦ (z p : R) * a p) ∘ e) from ?_]
  · have he := HasJacobian.of_MP e (s.measurePreserving_unipotentEquiv addHaar)
    have hz := HasJacobian.pi (fun p ↦ IsUnitVol.jacobian addHaar (z p))
    simpa only [inv_one, mul_one, one_mul] using (he.symm.comp (hz.comp he)).haar μ
  · funext u
    apply e.injective
    rw [Function.comp_apply, e.apply_symm_apply]
    funext p
    change (s.unipotentConj _ u).val.val _ _ = _
    rw [coe_unipotentConj, coe_blockP, block_scalar, diag_conj_apply]
    rfl

variable [CharactersDetermined R]

lemma jacobian_unipotentConj_block (μ : Measure (s.unipotent R)) [IsHaarMeasure μ]
    (a : L) :
    HasJacobian μ μ (s.unipotentConj (s.blockP a)) (s.delta a) := by
  obtain ⟨δ, hc, hj⟩ := exists_jacobian_action μ s.unipotentConj
    s.continuous_unipotentConj s.unipotentConj_mul s.one_unipotentConj s.mul_unipotentConj
  have eq := s.character_eq_of_scalar (δ.comp s.blockP) s.delta
    (hc.comp s.continuous_blockP) s.continuous_delta s.delta_pos
    (fun x ↦ (hj _).unique (s.conjugate_scalar μ x)) a
  rw [← eq]
  exact hj _

lemma jacobian_unipotentConj (μ : Measure (s.unipotent R)) [IsHaarMeasure μ]
    (g : s.parabolic R) :
    HasJacobian μ μ (s.unipotentConj g) (s.delta (s.proj g)) := by
  let u := s.unipotentPart g
  have hm : HasJacobian μ μ (fun x ↦ u * x * u⁻¹) 1 := by
    have hσ : SigmaFinite μ := inferInstance
    have hr : Regular μ := Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
    have := Unimodular.right μ
    rw [← one_mul (1 : ℝ)]
    exact
      (HasJacobian.of_MP (MeasurableEquiv.mulRight u⁻¹) (measurePreserving_mul_right μ _)).comp
        (HasJacobian.of_MP (MeasurableEquiv.mulLeft u) (measurePreserving_mul_left μ _))
  have h := hm.comp (s.jacobian_unipotentConj_block μ (s.proj g))
  rw [one_mul] at h
  convert h using 1
  funext x
  apply Subtype.ext
  simp only [Function.comp_apply, Subgroup.coe_mul, Subgroup.coe_inv, coe_unipotentConj,
    coe_blockP, u, coe_unipotentPart]
  group

end Blocks

namespace MGL

variable [TopologicalSpace R] [UnitVol R]

lemma delta_borel (g : borel n R) :
    (Blocks.ones n).delta ((Blocks.ones n).proj g) = borelDelta (diagProj g) :=
  (borelDelta_det _).symm

variable [IsTopologicalRing R] [T2Space R] [LocallyCompactSpace R] [SecondCountableTopology R]
  [MeasurableSpace R] [BorelSpace R] [IsUnitVol R] [CharactersDetermined R]

lemma jacobian_unipConj (μ : Measure (unip n R)) [IsHaarMeasure μ] (g : borel n R) :
    HasJacobian μ μ ((Blocks.ones n).unipotentConj g) (borelDelta (diagProj g)) := by
  rw [← delta_borel]
  exact (Blocks.ones n).jacobian_unipotentConj μ g

lemma jacobian_unipConj_diag (μ : Measure (unip n R)) [IsHaarMeasure μ]
    (a : Fin n → Rˣ) :
    HasJacobian μ μ ((Blocks.ones n).unipotentConj ⟨diag a, diag_mem_borel a⟩)
      (borelDelta a) := by
  simpa only [diagProj_diag] using jacobian_unipConj μ ⟨diag a, diag_mem_borel a⟩

end MGL

end OAI.NumberTheory.Langlands
