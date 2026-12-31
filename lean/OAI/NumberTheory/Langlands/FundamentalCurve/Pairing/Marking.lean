module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Raw
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Route

/-!
# Marking a chart

To compare a raw tensor with a target nuclear tensor, we work in a
common Hilbert space (P3 `att:gram`, without any family in the data).
This file records the elementary data needed to formulate alignment.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open Analysis.Langlands

open Forms HeckeLFunctions

variable {k : Type} [Field k] [Points k] {n n' : ℕ}

/-- Raw symmetric square. -/
abbrev Kit.TRaw (K : Kit k) (b : Bunch K.G.Z n) :=
  Square ℚ (K.Raw b)

/-- Hilbert model for chart points, containing the height space. -/
structure Marking (K : Kit k) (b : Bunch K.G.Z n) where
  E : Type
  [normed : NormedAddCommGroup E]
  [ips : InnerProductSpace ℝ E]
  put : Phi (K.A b) →+ E
  embed : K.H →ₗᵢ[ℝ] E

variable {K L : Kit k} {b : Bunch K.G.Z n} {c : Bunch L.G.Z n'}

namespace Marking

attribute [instance] normed ips

variable (m : Marking K b)

/-- Mark legwise raw points. -/
def point : K.Raw b →+ Legs n m.E where
  toFun x := WithLp.toLp 2 fun i => m.put (x.1 i)
  map_zero' := by ext; exact map_zero _
  map_add' _ _ := by ext; exact map_add m.put _ _

theorem point_apply (x) (i) : m.point x i = m.put (x.1 i) := rfl

theorem point_single (i) (x) :
    m.point (K.single b i x) = Legs.single ℝ i (m.put x.1) := by
  ext j
  rw [point_apply, Kit.single_apply, Legs.single_apply]
  split
  · rfl
  · exact map_zero _

/-- Include the harmonic legs isometrically. -/
def vectorI : K.V n →ₗᵢ[ℝ] Legs n m.E where
  toFun x := WithLp.toLp 2 fun i => m.embed (x i)
  map_add' _ _ := by ext; exact map_add m.embed _ _
  map_smul' _ _ := by ext; exact m.embed.map_smul _ _
  norm_map' x := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    simp

/-- Include the harmonic legs. -/
def vector : K.V n →L[ℝ] Legs n m.E :=
  m.vectorI.toContinuousLinearMap

theorem vector_apply (x) (i) : m.vector x i = m.embed (x i) := rfl

theorem vector_single (i) (x) :
    m.vector (Legs.single ℝ i x) = Legs.single ℝ i (m.embed x) := by
  ext j
  rw [vector_apply, Legs.single_apply, Legs.single_apply]
  split
  · rfl
  · exact map_zero _

@[simp] theorem norm_vector (x) : ‖m.vector x‖ = ‖x‖ := m.vectorI.norm_map _

theorem dist_single (i) (x) (y) :
    dist (m.point (K.single b i x)) (m.vector (Legs.single ℝ i y)) =
      dist (m.put x.1) (m.embed y) := by
  rw [point_single, vector_single, dist_eq_norm, ← map_sub, Legs.norm_single, dist_eq_norm]

/-- Mark raw tensors. -/
def mark : K.TRaw b →ₗ[ℚ] Tens n m.E := Square.mapP_rat ℝ m.point

theorem mark_mul (x y) :
    m.mark (Square.mul ℚ x y) = PSquare.mul ℝ (m.point x) (m.point y) :=
  Square.mapP_rat_mul ..

theorem mark_sq (x) :
    m.mark (Square.sq ℚ x) = PSquare.sq ℝ (m.point x) :=
  m.mark_mul x x

/-- Include nuclear tensors. -/
def goal : K.T n →L[ℝ] Tens n m.E := PSquare.map m.vector

theorem goal_mul (x y) :
    m.goal (PSquare.mul ℝ x y) = PSquare.mul ℝ (m.vector x) (m.vector y) :=
  PSquare.map_mul ..

theorem goal_sq (x) :
    m.goal (PSquare.sq ℝ x) = PSquare.sq ℝ (m.vector x) :=
  m.goal_mul x x

theorem norm_goal_le (x) : ‖m.goal x‖ ≤ ‖x‖ := by
  have hv : ‖m.vector‖ ≤ 1 :=
    m.vector.opNorm_le_bound zero_le_one fun y => by rw [m.norm_vector, one_mul]
  have ht : ‖m.goal‖ ≤ 1 :=
    (PSquare.norm_map_le m.vector).trans (pow_le_one₀ (norm_nonneg _) hv)
  simpa only [one_mul] using m.goal.le_of_opNorm_le ht x

end Marking

namespace Shift

/-- Compatibility on mixed Leg/H distances. -/
def IsMarked (r : Shift K L b c) (m : Marking K b) (m' : Marking L c) : Prop :=
  ∀ i x, x ∈ K.leg b i → ∀ v,
    dist (m'.put (Phi.map r.f x)) (m'.embed (r.pull i v)) ^ 2 =
      TimeGroup.scale (r.z i) * dist (m.put x) (m.embed v) ^ 2

/-- Shift on raw tensors. -/
def pullTRaw (r : Shift K L b c) : K.TRaw b →ₗ[ℚ] L.TRaw c := Square.map r.pullRaw

theorem pullTRaw_mul (r : Shift K L b c) (x y) :
    r.pullTRaw (Square.mul ℚ x y) = Square.mul ℚ (r.pullRaw x) (r.pullRaw y) :=
  Square.map_mul ..

end Shift
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
