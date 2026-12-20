module
public import OAI.NumberTheory.RankCircuits.LT.Base.Transfer
public import OAI.NumberTheory.RankCircuits.LT.Geo.Modulus

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
open MeasureTheory MeasureTheory.Measure
open scoped ENNReal


instance (r : Row) : Geo.JacGround (Ground r) := by
  cases r <;> dsimp [Ground] <;> infer_instance

namespace Spot
variable (v : Spot K r)

lemma norm_hom (f : v.F →ₐ[Ground r] Air r) (x : v.F) : ‖f x‖ = ‖x‖ := by
  obtain ⟨a,rfl⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨v.lift_injective, by rw [AlgHom.card, finrank, Fintype.card_coe]; rfl⟩).2 f
  obtain ⟨x,rfl⟩ := v.read_surjective x
  rw [lift_read, v.norm_read ((v.mem_fiber _).mp a.property)]

lemma mass_norm (x : v.F) : v.mass x = ‖Algebra.norm (Ground r) x‖ := by
  rw [← norm_algebraMap' (Air r), Algebra.norm_eq_prod_embeddings, norm_prod]
  simp [v.norm_hom, mass, AlgHom.card, v.finrank]

variable (μ : Measure v.F) [IsAddHaarMeasure μ]

lemma measure_mul {x : v.F} (hx : x ≠ 0) (s : Set v.F) :
    μ ((x * ·) '' s) = ENNReal.ofReal (v.mass x) * μ s := by
  rw [mass_norm, Algebra.norm_apply]
  exact Geo.JacGround.image_det μ (f:=Algebra.lmul (Ground r) v.F x)
    (by rw [← Algebra.norm_apply]; exact Algebra.norm_ne_zero_iff.mpr hx) s

lemma map_mul_measure {x : v.F} (hx : x ≠ 0) :
    μ.map (x * ·) = ENNReal.ofReal ((v.mass x)⁻¹) • μ := by
  rw [mass_norm, Algebra.norm_apply, ← norm_inv]
  exact Geo.JacGround.map_det μ (f:=Algebra.lmul (Ground r) v.F x)
    (by rw [← Algebra.norm_apply]; exact Algebra.norm_ne_zero_iff.mpr hx)

end Spot

namespace B

lemma basis_repr_diag {ι : Type*} [Fintype ι] (b : Module.Basis ι ℚ K) (r : Row)
    (x : K) (i : ι) :
    (basis r b).repr (diag r x) i = (b.repr x i : Ground r) := by
  nth_rw 1 [← b.sum_repr x]
  rw [_root_.map_sum]
  simp [diag_qsmul, ← basis_apply, Finsupp.single_apply]

lemma norm_diag (r : Row) (x : K) :
    Algebra.norm (Ground r) (diag r x) = (Algebra.norm ℚ x : Ground r) := by
  let b := Module.finBasis ℚ K
  change _ = Rat.castHom (Ground r) _
  rw [Algebra.norm_eq_matrix_det (basis r b), Algebra.norm_eq_matrix_det b, RingHom.map_det]
  congr 1
  ext
  simp [Algebra.leftMulMatrix_eq_repr_mul, basis_apply, ← map_mul, basis_repr_diag]

lemma mass_diag (r : Row) (x : K) :
    (diag r x).mass = ‖(Algebra.norm ℚ x : Ground r)‖ := by
  simp only [mass, diag_apply, ← norm_prod, ← map_prod]
  rw [Fintype.prod_equiv Emb.alg (fun a => a x) (fun a => a x) (fun _ => rfl),
    ← Algebra.norm_eq_prod_embeddings, eq_ratCast, map_ratCast]
  exact (show _ = ‖algebraMap (Ground r) (Air r) ((Algebra.norm ℚ x : Ground r))‖ by
    rw [map_ratCast]).trans (norm_algebraMap' _ _)

@[fun_prop] lemma continuous_mass : Continuous (mass (K:=K) (r:=r)) := by
  unfold mass; fun_prop

lemma mass_norm (x : B K r) : x.mass = ‖Algebra.norm (Ground r) x‖ := by
  refine DenseRange.induction_on (dense K r) x (isClosed_eq continuous_mass (Continuous.norm ?_))
    (fun x => by rw [mass_diag, norm_diag])
  change Continuous (fun y : B K r => Algebra.norm (Ground r) y)
  simp_rw [Algebra.norm_eq_matrix_det (Module.finBasis (Ground r) (B K r))]
  exact Continuous.matrix_det
    (Algebra.leftMulMatrix (Module.finBasis (Ground r) (B K r))).toLinearMap.continuous_of_finiteDimensional

lemma mass_pos {x : B K r} (hx : IsUnit x) : 0 < x.mass := by
  rw [mass_norm, norm_pos_iff]
  exact (hx.map _).ne_zero

variable (μ : Measure (B K r)) [IsAddHaarMeasure μ]

lemma measure_mul {x : B K r} (hx : IsUnit x) (s : Set (B K r)) :
    μ ((x * ·) '' s) = ENNReal.ofReal x.mass * μ s := by
  rw [mass_norm, Algebra.norm_apply]
  exact Geo.JacGround.image_det μ (f:=Algebra.lmul (Ground r) _ x)
    (by rw [← Algebra.norm_apply]; exact (hx.map _).ne_zero) s

lemma map_mul_measure {x : B K r} (hx : IsUnit x) :
    μ.map (x * ·) = ENNReal.ofReal x.mass⁻¹ • μ := by
  rw [mass_norm, Algebra.norm_apply, ← norm_inv]
  exact Geo.JacGround.map_det μ (f:=Algebra.lmul (Ground r) _ x)
    (by rw [← Algebra.norm_apply]; exact (hx.map _).ne_zero)
