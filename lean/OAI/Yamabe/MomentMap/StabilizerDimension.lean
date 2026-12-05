module

public import OAI.Yamabe.MomentMap.RepresentationTangent
public import OAI.Yamabe.MomentMap.RepresentationProper
public import OAI.Yamabe.MomentMap.RepresentationWeights
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace OAI

@[expose] public section

/-!
# Infinitesimal identities for the companion coefficient representation

These are the commutator and symplectic identities used in the orbit arguments
of the companion paper. All actions and forms refer to the weight coordinates
of `MomentMap`.
-/

namespace Yamabe.MomentMap.Stabilizer

open Complex Finset
open scoped ComplexConjugate
noncomputable section

theorem sqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

/-- The adjoint of a complexified generator. -/
def adj (T : LieCoordinates) : LieCoordinates
  | .inl (k, h) => conj (if h = 0 then diagonalCoefficient T k else if h = 1 then lower T k else raise T k)
  | .inr _ => conj (circle T)

/-- Complex matrix commutator in the defining representations. -/
def bracket (T U : LieCoordinates) : LieCoordinates
  | .inl (k, h) =>
      if h = 0 then raise T k * lower U k - raise U k * lower T k
      else if h = 1 then 2 * (diagonalCoefficient T k * raise U k - diagonalCoefficient U k * raise T k)
      else 2 * (diagonalCoefficient U k * lower T k - diagonalCoefficient T k * lower U k)
  | .inr _ => 0

@[simp] theorem adj_adj (T : LieCoordinates) : adj (adj T) = T := by
  funext i
  rcases i with ⟨k, h⟩ | ⟨⟩
  · fin_cases h <;> simp [adj, diagonalCoefficient, lower, raise]
  · simp [adj, circle]

theorem adj_generator (i : Axis) : adj (generator i) = generator i := by
  funext j
  rcases i with ⟨k, h⟩ | ⟨⟩ <;> rcases j with ⟨l, g⟩ | ⟨⟩
  · by_cases e : k = l <;> fin_cases h <;> fin_cases g <;>
      simp [adj, diagonalCoefficient, raise, lower, generator, direction, e]
  · fin_cases h <;> simp [adj, circle, generator, direction]
  · fin_cases g <;> simp [adj, diagonalCoefficient, raise, lower, generator, direction]
  · simp [adj, circle, generator, direction]

theorem act_zero (T : LieCoordinates) : act T 0 = 0 := by
  simpa only [zero_smul] using act_smul 0 T 0

theorem zero_act (v : CoefficientSpace) : act 0 v = 0 := (infinitesimal v).map_zero

set_option maxHeartbeats 6000000 in
/-- The Lie algebra algebra action preserves commutators. -/
theorem bracket_act (T U : LieCoordinates) (v : CoefficientSpace) :
    act (bracket T U) v = act T (act U v) - act U (act T v) := by
  funext i
  rcases i with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [act, bracket, doublet, triplet, sign, circle, diagonalCoefficient, raise, lower] <;>
    ring_nf <;> simp only [sqrt2_sq] <;> ring

set_option maxHeartbeats 4000000 in
theorem pairing_adj (T : LieCoordinates) (v w : CoefficientSpace) :
    pairing (act T v) w = pairing v (act (adj T) w) := by
  simp [pairing, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_succ, act, adj,
    doublet, triplet, sign, diagonalCoefficient, raise, lower, circle, map_ofNat]
  ring

theorem J_act (T : LieCoordinates) (v : CoefficientSpace) : J (act T v) = -act (adj T) (J v) := by
  funext i
  rcases i with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [J, act, adj, doublet, triplet, sign, diagonalCoefficient, raise, lower, circle, map_ofNat] <;> ring

theorem pairing_swap (v w : CoefficientSpace) : conj (pairing v w) = pairing w v := by
  simp only [pairing, map_sum, map_mul, conj_conj, mul_comm]

theorem J_pairing (v w : CoefficientSpace) : pairing (J v) (J w) = pairing w v := by
  simp [pairing, J, sign, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_succ]
  ring

theorem J_add (v w : CoefficientSpace) : J (v + w) = J v + J w := by
  funext i
  rcases i with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> simp only [J, Pi.add_apply, map_add, mul_add]

theorem J_csmul (a : ℂ) (v : CoefficientSpace) : J (a • v) = conj a • J v := by
  funext i
  rcases i with ⟨b, c, d⟩ | ⟨b, c, d⟩ <;>
    simp only [J, Pi.smul_apply, smul_eq_mul, map_mul] <;> ring

/-- The Hermitian pairing as a functional of its second argument. -/
def pairingLinear (v : CoefficientSpace) : CoefficientSpace →ₗ[ℂ] ℂ where
  toFun := pairing v
  map_add' _ _ := by simp only [pairing, Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' _ _ := by simp [pairing, mul_left_comm, mul_add, mul_sum]

@[simp] theorem pairing_zero (v : CoefficientSpace) : pairing v 0 = 0 := (pairingLinear v).map_zero

theorem pairing_sub (v w x : CoefficientSpace) : pairing v (w - x) = pairing v w - pairing v x :=
  (pairingLinear v).map_sub w x

theorem pairing_add (v w x : CoefficientSpace) : pairing v (w + x) = pairing v w + pairing v x :=
  (pairingLinear v).map_add w x

theorem pairing_csmul (v w : CoefficientSpace) (a : ℂ) : pairing v (a • w) = a * pairing v w :=
  (pairingLinear v).map_smul a w

theorem neg_pairing (v w : CoefficientSpace) : pairing (-v) w = -pairing v w := by
  simp only [pairing, Pi.neg_apply, map_neg, neg_mul, sum_neg_distrib]

theorem omega_swap (v w : CoefficientSpace) : omega w v = -omega v w := by
  unfold omega
  rw [← J_pairing v (J w), J_square]
  exact (pairingLinear (J v)).map_neg w

theorem omega_act (T : LieCoordinates) (v w : CoefficientSpace) : omega (act T v) w = -omega v
    (act T w) := by
  simp only [omega, J_act, neg_pairing, pairing_adj, adj_adj]

end
end Yamabe.MomentMap.Stabilizer

end
end OAI

namespace OAI

@[expose] public section

/-!
# Isotropy at a zero of the companion moment

At a common zero of the moment the radial vector and all Hermitian orbit
tangent vectors have real Hermitian pairings and zero symplectic pairings.
This gives an alternative route to nonvanishing of the companion moment.
-/

namespace Yamabe.MomentMap.Stabilizer

open Complex Finset
open scoped ComplexConjugate
noncomputable section

theorem directions_span (T : LieCoordinates) : (∑ i, T i • direction i) = T := by
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, direction, mul_ite, mul_one, mul_zero,
    Fintype.sum_ite_eq']

/-- Vanishing on the Hermitian basis implies vanishing on the complexification. -/
theorem vanish_generators (F : LieCoordinates →ₗ[ℂ] ℂ) (h : ∀ i, F (generator i) = 0)
    (T : LieCoordinates) :
    F T = 0 := by
  have hd (i) : F (direction i) = 0 := by
    rcases i with ⟨k, l⟩ | ⟨⟩
    · have hp := h (.inl (k, 1))
      have hm := h (.inl (k, 2))
      simp [generator] at hp hm
      fin_cases l
      · exact h (.inl (k, 0))
      · change F (direction (.inl (k, 1))) = 0
        linear_combination (hp - hm) / 2
      · change F (direction (.inl (k, 2))) = 0
        linear_combination (hp + hm) / 2
    · exact h (.inr ())
  rw [← directions_span T, map_sum]
  simp only [map_smul, hd, smul_zero, sum_const_zero]

theorem pairing_hermitian {T : LieCoordinates} (ht : adj T = T) (v : CoefficientSpace) :
    conj (pairing v (act T v)) = pairing v (act T v) := by
  rw [pairing_swap, pairing_adj, ht]

/-- Express the concrete moment equations against arbitrary complex generators. -/
theorem moment_zero_iff (v : CoefficientSpace) :
    moment v = 0 ↔ ∀ T : LieCoordinates, pairing v (act T v) = 0 ∧ omega v (act T v) = 0 := by
  constructor
  · intro hv T
    have hm i : realMoment v i = 0 := congrArg Prod.fst (congrFun hv i)
    have hn i : complexMoment v i = 0 := congrArg Prod.snd (congrFun hv i)
    constructor
    · apply vanish_generators ((pairingLinear v).comp (infinitesimal v)) _ T
      intro i
      change pairing v (act (generator i) v) = 0
      rw [← conj_eq_iff_re.mp (pairing_hermitian (adj_generator i) v)]
      change (realMoment v i : ℂ) = 0
      rw [hm, ofReal_zero]
    · apply vanish_generators ((pairingLinear (J v)).comp (infinitesimal v)) _ T
      intro i
      change omega v (act (generator i) v) = 0
      simpa [complexMoment] using hn i
  · intro h
    funext i
    simp [moment, realMoment, complexMoment, (h (generator i)).1, (h (generator i)).2]

theorem tangent_real {v : CoefficientSpace} (hv : moment v = 0) {T U : LieCoordinates}
    (ht : adj T = T) (hu : adj U = U) :
    conj (pairing (act T v) (act U v)) = pairing (act T v) (act U v) := by
  have h := ((moment_zero_iff v).1 hv (bracket U T)).1
  rw [bracket_act, pairing_sub, sub_eq_zero] at h
  rw [pairing_swap, pairing_adj U, pairing_adj T, ht, hu, h]

theorem tangent_iso {v : CoefficientSpace} (hv : moment v = 0) (T U : LieCoordinates) :
    omega (act T v) (act U v) = 0 := by
  have h := ((moment_zero_iff v).1 hv (bracket T U)).2
  rw [bracket_act, omega, pairing_sub, sub_eq_zero] at h
  change omega v (act T (act U v)) = omega v (act U (act T v)) at h
  have h₁ := omega_act T v (act U v)
  have h₂ := omega_act U v (act T v)
  rw [omega_swap (act T v) (act U v)] at h₂
  linear_combination (h₁ - h₂ - h) / 2

theorem pairing_add_left (v w x : CoefficientSpace) : pairing
    (v + w) x = pairing v x + pairing w x := by
  rw [← pairing_swap, pairing_add, map_add, pairing_swap, pairing_swap]

theorem pairing_rsmul (c : ℝ) (v w : CoefficientSpace) : pairing v (c • w) =
    (c : ℂ) * pairing v w := by
  rw [← IsScalarTower.algebraMap_smul ℂ c w]
  exact pairing_csmul v w _

theorem pairing_rsmul_left (c : ℝ) (v w : CoefficientSpace) : pairing (c • v) w =
    (c : ℂ) * pairing v w := by
  rw [← pairing_swap, pairing_rsmul, map_mul, conj_ofReal, pairing_swap]

theorem omega_self (v : CoefficientSpace) : omega v v = 0 := by
  linear_combination (omega_swap v v) / 2

/-- Pairing on the radial extension of the orbit tangent. -/
theorem radial_pairing {v : CoefficientSpace} (hv : moment v = 0) (a b : ℝ) (T U : LieCoordinates) :
    pairing (a • v + act T v) (b • v + act U v) =
      (a * b * normSq v : ℝ) + pairing (act T v) (act U v) := by
  have ht : pairing (act T v) v = 0 := by
    rw [pairing_adj, ((moment_zero_iff v).1 hv _).1]
  rw [pairing_add_left, pairing_add, pairing_add, pairing_rsmul, pairing_rsmul,
    pairing_rsmul_left, pairing_rsmul_left, pairing_self, ((moment_zero_iff v).1 hv U).1, ht]
  push_cast
  ring

theorem radial_iso {v : CoefficientSpace} (hv : moment v = 0) (a b : ℝ) (T U : LieCoordinates) :
    omega (a • v + act T v) (b • v + act U v) = 0 := by
  have ht := ((moment_zero_iff v).1 hv T).2
  have hu := ((moment_zero_iff v).1 hv U).2
  have htu := tangent_iso hv T U
  have h₁ := omega_self v
  have h₂ : omega (act T v) v = 0 := by rw [omega_swap, ht, neg_zero]
  unfold omega at hu htu h₁ h₂ ⊢
  simp only [J_add, J_smul, pairing_add_left, pairing_add, pairing_rsmul, pairing_rsmul_left,
    hu, htu, h₁, h₂, mul_zero, add_zero]

end
end Yamabe.MomentMap.Stabilizer

end
end OAI

namespace OAI

@[expose] public section

/-!
# Dimension of a totally real isotropic subspace

If the Hermitian form is real and the symplectic form vanishes on a real
subspace W, the four real subspaces W, iW, JW, iJW form a direct sum.
We apply this inside the weights fixed by a diagonal Lie subalgebra.
-/

namespace Yamabe.MomentMap.Stabilizer

open Complex Finset
open scoped ComplexConjugate
noncomputable section
open Classical

theorem finrank_complex_family (α : Type*) [Fintype α] :
    Module.finrank ℝ (α → ℂ) = 2 * Fintype.card α := by
  rw [Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex, mul_comm]

theorem split_real {a b : ℂ} (ha : conj a = a) (hb : conj b = b)
    (he : a + I * b = 0) : a = 0 ∧ b = 0 := by
  have he' := congrArg (starRingEnd ℂ) he
  simp only [map_add, map_mul, conj_I, ha, hb, map_zero] at he'
  have hz : a = 0 := by linear_combination (he + he') / 2
  rw [hz, zero_add, mul_eq_zero] at he
  exact ⟨hz, he.resolve_left I_ne_zero⟩

theorem pairing_self_zero {v : CoefficientSpace} (h : pairing v v = 0) : v = 0 := by
  rw [pairing_self, ofReal_eq_zero] at h
  exact (MomentMap.normSq_eq_zero v).mp h

variable (W : Submodule ℝ CoefficientSpace)

/-- Scalar extension in the explicit quaternionic structure. -/
def extendFour : (W × W) × (W × W) →ₗ[ℝ] CoefficientSpace where
  toFun x := x.1.1.val + I • x.1.2.val + J x.2.1.val + I • J x.2.2.val
  map_add' x y := by
    simp [J_add, smul_add]
    abel
  map_smul' a x := by
    simp [J_smul, smul_add, smul_comm I a]

theorem extend_injective (hr : ∀ x y : W, conj (pairing x y) = pairing x y)
    (hi : ∀ x y : W, omega x y = 0) : Function.Injective (extendFour W) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨⟨x, y⟩, ⟨z, t⟩⟩ he
  change x.val + I • y.val + J z.val + I • J t.val = 0 at he
  have hi' (a b : W) : pairing (J a) b = 0 := hi a b
  have hi'' (a b : W) : pairing a (J b) = 0 := by rw [← pairing_swap, hi', map_zero]
  have left (a : W) : pairing a x = 0 ∧ pairing a y = 0 := by
    apply split_real (hr a x) (hr a y)
    have hp := congrArg (pairing a) he
    simpa only [pairing_add, pairing_csmul, hi'', mul_zero, add_zero, pairing_zero] using hp
  have right (a : W) : pairing z a = 0 ∧ pairing t a = 0 := by
    apply split_real (hr z a) (hr t a)
    have hp := congrArg (pairing (J a)) he
    simpa only [pairing_add, pairing_csmul, hi', mul_zero, zero_add, J_pairing, pairing_zero]
      using hp
  have hx : x = 0 := Subtype.ext (pairing_self_zero (left x).1)
  have hy : y = 0 := Subtype.ext (pairing_self_zero (left y).2)
  have hz : z = 0 := Subtype.ext (pairing_self_zero (right z).1)
  have ht : t = 0 := Subtype.ext (pairing_self_zero (right t).2)
  rw [hx, hy, hz, ht]
  rfl

def supported (t : DiagonalSpace) (v : CoefficientSpace) : Prop :=
  ∀ i, i ∉ fixedWeights t → v i = 0

theorem supported_J {t : DiagonalSpace} {v : CoefficientSpace} (h : supported t v) : supported t
    (J v) := by
  intro i hi
  have ho : opposite i ∉ fixedWeights t := by
    simpa [fixedWeights, zeroWeight_opposite] using hi
  have hz := h (opposite i) ho
  rcases i with ⟨a, b, c⟩ | ⟨a, b, d⟩ <;> simp only [opposite] at hz <;>
    simp only [J, hz, map_zero, mul_zero]

def restrictFixed (t : DiagonalSpace) : CoefficientSpace →ₗ[ℝ] (↥(fixedWeights t) → ℂ) where
  toFun v i := v i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Real dimension bound inside the fixed weight subspace. -/
theorem isotropic_bound (t : DiagonalSpace) (hs : ∀ x : W, supported t x)
    (hr : ∀ x y : W, conj (pairing x y) = pairing x y) (hi : ∀ x y : W, omega x y = 0) :
    2 * Module.finrank ℝ W ≤ (fixedWeights t).card := by
  have hinj : Function.Injective ((restrictFixed t).comp (extendFour W)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    apply extend_injective W hr hi
    rw [map_zero]
    funext i
    by_cases he : i ∈ fixedWeights t
    · exact congrFun hy ⟨i, he⟩
    · change y.1.1.val i + I * y.1.2.val i + J y.2.1.val i + I * J y.2.2.val i = 0
      rw [hs _ _ he, hs _ _ he, supported_J (hs _) _ he, supported_J (hs _) _ he]
      ring
  have hb := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_prod, finrank_complex_family, Fintype.card_coe] at hb
  omega

end
end Yamabe.MomentMap.Stabilizer

end

end OAI
