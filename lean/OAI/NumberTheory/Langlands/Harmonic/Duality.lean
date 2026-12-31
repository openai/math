module

public import OAI.CategoryTheory.Langlands.AntiUnit.ExponentDual

/-!
# Poincaré duality in the flow

Paper 02 fc:flow:perfect. Here the integral is `n` times the orientation coefficient,
where `n` is any nonzero normalization (e.g. the field degree). The duality for
coefficients is specified by a Riesz antiunitary intertwiner `c`: thus
`⟪c v, w⟫` is the evaluation pairing.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open Analysis.Langlands CategoryTheory.Langlands

open AntiUnit Function TimeGroup _root_.TensorProduct
open scoped InnerProductSpace

variable {K : Type*} [Group K] [TopologicalSpace K] (H : Harmonic K)
    (d : Fin 3)

private def baseConj : ℂ ≃ₗᵢ⋆[ℂ] ℂ where
  toFun := starRingEnd ℂ
  invFun := starRingEnd ℂ
  left_inv := starRingEnd_self_apply
  right_inv := starRingEnd_self_apply
  map_add' := map_add _
  map_smul' := map_mul _
  norm_map' := Complex.norm_conj

@[no_expose] def baseD : (i : Fin 3) → H.base i ≃ₗᵢ⋆[ℂ] H.base i.rev
  | 0 => baseConj
  | 1 => H.quat.J
  | 2 => baseConj

lemma baseD_one (x) : H.baseD 1 x = H.quat.J x := by
  rw [baseD]

lemma baseD_sc (z) :
    Semiconj (H.baseD d) ((H.base d).ρ z) ((H.base d.rev).ρ z) := by
  fin_cases d
  · exact fun _ => rfl
  · exact H.commute z
  · exact fun _ => rfl

/-- Orientation coefficient. -/
def cupCoeff (x y) := ⟪H.baseD d x, y⟫_ℂ

lemma cupCoeff_one (x y) : H.cupCoeff 1 x y = H.quat.omega x y := by
  rw [cupCoeff, baseD_one, H.quat.omega_apply]

lemma cupCoeff_zero (x y : ℂ) : H.cupCoeff 0 x y = x * y := by
  change ⟪starRingEnd ℂ x, y⟫_ℂ = _
  simp [mul_comm]

lemma cupCoeff_two (x y : ℂ) : H.cupCoeff 2 x y = x * y := by
  change ⟪starRingEnd ℂ x, y⟫_ℂ = _
  simp [mul_comm]

variable {B : OpenSubgroup K} (E F : HilbRep (TimeGroup B))
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (c : E ≃ₗᵢ⋆[ℂ] F)

def coeffD : H.coeff d B E ≃ₗᵢ⋆[ℂ] H.coeff d.rev B F :=
  AntiUnit.tensor (H.baseD d) c

lemma coeffD_tmul (x : H.base d) (v : E) :
    H.coeffD d E F c (x ⊗ₜ[ℂ] v) = H.baseD d x ⊗ₜ[ℂ] c v :=
  tensor_tmul ..

/-- Orientation coefficient after pairing coefficients. -/
def pair (x y) := ⟪H.coeffD d E F c x, y⟫_ℂ

lemma pair_tmul (x : H.base d) (v : E) (y : H.base d.rev) (w : F) :
    H.pair d E F c (x ⊗ₜ[ℂ] v) (y ⊗ₜ[ℂ] w) =
      H.cupCoeff d x y * ⟪c v, w⟫_ℂ := by
  rw [pair, coeffD_tmul, cupCoeff]
  exact inner_tmul ..

variable (hc : ∀ z, Semiconj c (E.ρ z) (F.ρ z))
include hc

lemma coeffD_sc (z) :
    Semiconj (H.coeffD d E F c) ((H.unitCoeff d B E).ρ z)
      ((H.unitCoeff d.rev B F).ρ z) := by
  intro v
  change H.base d ⊗[ℂ] E at v
  induction v with
  | add _ _ h h' => rw [map_add, map_add, map_add, map_add, h, h']
  | tmul x y =>
    unfold unitCoeff
    rw [HilbRep.tensorFin_tmul, coeffD_tmul, coeffD_tmul,
      HilbRep.tensorFin_tmul, hc z _]
    exact congrArg (· ⊗ₜ[ℂ] _) (H.baseD_sc d (incl B z) x)

omit hc in
private lemma coeff_k (k : B) :
    (H.coeff d B E).ρ (1,k) = (H.unitCoeff d B E).ρ (1,k) := by
  simpa using H.coeff_pull d B E (1,k)⁻¹

lemma coeffD_field (x) :
    x ∈ (H.coeff d B E).field ↔ H.coeffD d E F c x ∈ (H.coeff d.rev B F).field := by
  rw [HilbRep.mem_field, HilbRep.mem_field]
  refine forall_congr' fun k => ?_
  rw [coeff_k, coeff_k, ← H.coeffD_sc d E F c hc _ _, (H.coeffD d E F c).injective.eq_iff]

def flowD : H.flow d B E ≃ₗᵢ⋆[ℂ] H.flow d.rev B F :=
  restrict (H.coeffD d E F c) _ _ (H.coeffD_field d E F c hc)

omit hc in
private lemma hw : (weight d : ℂ) + weight d.rev = 1 := by
  fin_cases d <;> norm_num [weight, Fin.rev]

omit hc in
private lemma pair_aux {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (D : V ≃ₗᵢ⋆[ℂ] W)
    (v₀ v : V →L[ℂ] V) (w₀ w : W →L[ℂ] W)
    (t : Multiplicative ℝ)
    (hv : v₀ = timeExp (weight d) t • v) (hw' : w₀ = timeExp (weight d.rev) t • w)
    (hu : ∀ y, ‖w y‖ = ‖y‖) (hs : Semiconj D v w)
    (x y) : ⟪D (v₀ x), w₀ y⟫_ℂ = timeExp 1 t * ⟪D x, y⟫_ℂ := by
  let u : W →ₗᵢ[ℂ] W := ⟨w.toLinearMap, hu⟩
  have hi a b : ⟪w a, w b⟫_ℂ = ⟪a, b⟫_ℂ := u.inner_map_map a b
  rw [hv, hw', smul_apply, smul_apply,
    D.map_smulₛₗ, inner_smul_left, inner_smul_right, starRingEnd_self_apply,
    hs x, hi, ← mul_assoc,
    timeExp_apply, timeExp_apply, ← Complex.exp_add, ← add_mul, hw, timeExp_apply]

lemma pair_pull (hu : F.Unitary) (z) (x y) :
    H.pair d E F c ((H.coeff d B E).ρ z⁻¹ x) ((H.coeff d.rev B F).ρ z⁻¹ y) =
      timeExp 1 z.1 * H.pair d E F c x y :=
  pair_aux d (H.coeffD d E F c) _ _ _ _ _
    (H.coeff_pull d B E z) (H.coeff_pull d.rev B F z)
    (H.unitCoeff_unitary d.rev B F hu _) (H.coeffD_sc d E F c hc _) x y

lemma covariant_flowD (hu : F.Unitary) : Covariant (V := H.flow d B E) (W := H.flow d.rev B F)
    (H.flowD d E F c hc) := by
  intro t x y
  change H.pair d E F c ((H.coeff d B E).ρ (t⁻¹, 1) x.val)
      ((H.coeff d.rev B F).ρ (t⁻¹, 1) y.val) = _
  have hp := H.pair_pull d E F c hc hu (t,1) x.val y.val
  rw [show ((t,1) : TimeGroup B)⁻¹ = (t⁻¹,1) from Prod.ext rfl inv_one] at hp
  exact hp

/-- Poincaré duality for the field space. -/
theorem perfect_field {n : ℂ} (hn : n ≠ 0) :
    Perfect (fun (v : H.flow d B E) (w : H.flow d.rev B F) =>
      n * H.pair d E F c v.val w.val) :=
  perfect (H.flowD d E F c hc) hn

theorem perfect_exponent (hu : E.Unitary) (hu' : F.Unitary)
    (s : ℂ) {n : ℂ} (hn : n ≠ 0) :
    Perfect (fun (v : (H.flow d B E).exponent s) (w : (H.flow d.rev B F).exponent (1-s)) =>
      n * H.pair d E F c v.val.val w.val.val) :=
  perfect_exp _ (H.covariant_flowD d E F c hc hu')
    (H.flow_hasWeight d B E hu) (H.flow_hasWeight _ B F hu') s hn

theorem pair_zero (hu : F.Unitary) {s t : ℂ} (hne : s + t ≠ 1)
    (v : (H.flow d B E).exponent s) (w : (H.flow d.rev B F).exponent t) :
    H.pair d E F c v.val.val w.val.val = 0 :=
  AntiUnit.orthogonal _ (H.covariant_flowD d E F c hc hu) hne v.prop w.prop

end OAI.NumberTheory.Langlands.Harmonic
