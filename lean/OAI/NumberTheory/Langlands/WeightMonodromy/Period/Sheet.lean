module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Setup
public import Mathlib.Topology.Instances.Matrix

/-!
# One sheet

Trace pairing and regular action. When setting up Galois quotients one may use
`Sheet.regular` instead of `A`: then reading the lattice coordinates costs no precision.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open Matrix

variable {E G : Type} [Field E] [NumberField E] [Group G] [TopologicalSpace G] {d : ℕ}

namespace Sheet

variable (S : Sheet E G d)

lemma mulVec_V_injective : Function.Injective S.V.mulVec := by
  intro x y h
  have h' : S.ι ∘ x = S.ι ∘ y := by
    refine mulVec_injective_of_isUnit S.isUnit_V (funext fun i => ?_)
    change (S.V.map S.ι *ᵥ (S.ι ∘ x)) i = (S.V.map S.ι *ᵥ (S.ι ∘ y)) i
    rw [← RingHom.map_mulVec, ← RingHom.map_mulVec, h]
  exact funext fun i => Subtype.ext (congrFun h' i)

lemma a_eq_iff {g h : G} : S.a g = S.a h ↔ S.A g = S.A h := by
  rw [← S.mulVec_V_injective.eq_iff, S.V_mul_a, S.V_mul_a, vec_inj]

lemma V_col (i : Axis d) : S.V.col i = (S.A (S.basis i)).vec := by
  rw [← V_mul_a, a_basis, mulVec_single]
  simp

lemma a_mul_J (g : G) : S.a g ᵥ* S.J = ((S.A g)ᵀ).vec := by
  funext i
  exact (dotProduct_comm _ (S.V i.swap)).trans (congrFun (S.V_mul_a g) i.swap)

/-- The key pairing giving trace data, also usable modulo any precision. -/
lemma low_dot_Y (u w : G) :
    S.low u ⬝ᵥ S.Y w = (S.A (w * u⁻¹)).trace := by
  rw [Y, low, dotProduct_mulVec, a_mul_J, vec_dotProduct_vec, transpose_transpose,
      map_mul, trace_mul_comm]

lemma low_basis (i : Axis d) : S.low (S.basis i)⁻¹ = Pi.single i 1 := by
  rw [low, inv_inv, a_basis]

lemma isUnit_J : IsUnit (S.ι.mapMatrix S.J) :=
  (isUnit_submatrix_equiv (Equiv.refl (Axis d)) (Equiv.prodComm ..)).mpr
    ((isUnit_transpose _).mpr S.isUnit_V)

lemma continuous_vec_A : Continuous (fun g => (S.A g).vec) := by
  simp_rw [← S.V_mul_a]
  exact continuous_const.matrix_mulVec S.continuous_a

lemma continuous_A : Continuous S.A :=
  continuous_matrix fun i j => (continuous_apply (j, i)).comp S.continuous_vec_A

lemma continuous_Y : Continuous S.Y :=
  continuous_const.matrix_mulVec S.continuous_vec_A

lemma continuous_low [ContinuousInv G] : Continuous S.low :=
  S.continuous_a.comp continuous_inv

open scoped Kronecker

def reg (g : G) : Matrix (Axis d) (Axis d) S.O :=
  of (fun i j => S.a (g * S.basis j) i)

lemma V_mul_reg (g : G) :
    S.V * S.reg g = ((1 : BoxMat d S.O) ⊗ₖ S.A g) * S.V := by
  refine Matrix.ext fun i j => ?_
  change (S.V *ᵥ S.a (g * S.basis j)) i =
    (((1 : BoxMat d S.O) ⊗ₖ S.A g) *ᵥ S.V.col j) i
  rw [V_mul_a, map_mul, vec_mul_eq_mulVec, V_col]

lemma reg_mul_a (g h : G) : S.reg g *ᵥ S.a h = S.a (g * h) := by
  apply S.mulVec_V_injective
  rw [mulVec_mulVec, V_mul_reg, ← mulVec_mulVec, V_mul_a, V_mul_a, map_mul,
    ← vec_mul_eq_mulVec]

/-- Left action on the lattice of matrices, expressed in the chosen basis. -/
def regular : G →* Matrix (Axis d) (Axis d) S.O where
  toFun := S.reg
  map_one' := by
    ext i j
    simp [reg, a_basis, Pi.single_apply, one_apply]
  map_mul' g h := Matrix.ext fun i j => by
    change S.a (g * h * _) _ = (S.reg g *ᵥ S.a _) _
    rw [reg_mul_a, mul_assoc]

lemma regular_col (g : G) (j : Axis d) :
    (S.regular g).col j = S.a (g * S.basis j) := rfl

lemma regular_mul_a (g h : G) : S.regular g *ᵥ S.a h = S.a (g * h) :=
  S.reg_mul_a g h

lemma regular_mul_a_one (g : G) : S.regular g *ᵥ S.a 1 = S.a g := by
  rw [regular_mul_a, mul_one]

lemma regular_eq_iff {g h : G} : S.regular g = S.regular h ↔ S.A g = S.A h := by
  constructor
  · intro e
    rw [← S.a_eq_iff, ← S.regular_mul_a_one g, ← S.regular_mul_a_one h, e]
  · intro e
    refine Matrix.ext fun i j => congrFun (S.a_eq_iff.mpr (show S.A (g * S.basis j) =
      S.A (h * S.basis j) from ?_)) i
    rw [map_mul, map_mul, e]

lemma regular_eq_one {g : G} : S.regular g = 1 ↔ S.A g = 1 := by
  simpa only [map_one] using S.regular_eq_iff (g := g) (h := 1)

lemma continuous_regular [ContinuousMul G] : Continuous S.regular :=
  continuous_matrix fun i _ =>
    (continuous_apply i).comp (S.continuous_a.comp (continuous_id.mul continuous_const))

end Sheet

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
