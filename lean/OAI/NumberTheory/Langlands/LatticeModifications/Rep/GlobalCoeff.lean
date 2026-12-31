module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rep.LocalCoeff
public import OAI.NumberTheory.Langlands.AdeleRat
public import OAI.NumberTheory.Langlands.AdeleMap
import OAI.NumberTheory.Langlands.TraceNormProperties

/-!
# Global regular coefficients

Defined by pairing with the trace dual. This avoids a separate adelic
restricted-product construction. Local compatibility is transferred
from principal elements by weak approximation.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rep

open Langlands
open Matrix _root_.NumberField Module Filter Topology

variable (F : Type) [Field F] [NumberField F]

private def c (x : Adele F) : Matrix (BI F) (BI F) (Adele ℚ) :=
  of fun i j => Adele.trace (algebraMap ℚ F)
    (x * algebraMap F _ (basis F j) * algebraMap F _ ((basis F).traceDual i))

private lemma c_rat (x : F) (i j) :
    c F (algebraMap F _ x) i j = algebraMap ℚ _ (coeffQ F x i j) := by
  rw [c, of_apply, ← map_mul, ← map_mul, Adele.trace_algebraMap, coeffQ,
    Algebra.leftMulMatrix_eq_repr_mul, RingHom.algebraTrace_algebraMap]
  congr 1
  simpa using ((basis F).traceDual.traceDual_repr_apply (x * basis F j) i).symm

private lemma coord {x : Adele F} {l : Filter F}
    (hx : Adele.CoordTendsto (algebraMap F _) l x) (i j) :
    Adele.CoordTendsto (fun y => c F (algebraMap F _ y) i j) l (c F x i j) :=
  ((hx.mul (.const _)).mul (.const _)).trace _

private lemma recovery (x : Adele F) (j) :
    ∑ i, Adele.map (algebraMap ℚ F) (c F x i j) * algebraMap F _ (basis F i) =
      x * algebraMap F _ (basis F j) := by
  obtain ⟨l, _, hx⟩ := Adele.exists_coordTendsto x
  refine (Adele.CoordTendsto.sum _ (fun i _ =>
    ((coord F hx i j).map _).mul (.const _))).unique (hx.mul (.const _)) fun y => ?_
  simp only [c_rat, Adele.map_algebraMap, coeffQ, Algebra.leftMulMatrix_eq_repr_mul,
    ← map_mul, ← map_sum, ← Algebra.smul_def, Basis.sum_repr]

private lemma c_mul (x y : Adele F) : c F (x * y) = c F x * c F y := by
  ext1 i j
  rw [Matrix.mul_apply]
  conv_lhs =>
    rw [c, of_apply, mul_assoc x, ← recovery, Finset.mul_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm x, mul_assoc, Adele.trace_map_mul, mul_comm]
  rfl

public def coeffA : Adele F →+* Matrix (BI F) (BI F) (Adele ℚ) where
  toFun := c F
  map_zero' := Matrix.ext fun i j => by simp [c]
  map_add' x y := Matrix.ext fun i j => by simp [c, add_mul]
  map_mul' := c_mul F
  map_one' := Matrix.ext fun i j => by
    simpa [one_apply] using c_rat F 1 i j

public lemma continuous_coeffA : Continuous (coeffA F) :=
  continuous_matrix fun _ _ => (Adele.trace _).continuous.comp
    ((continuous_id.mul continuous_const).mul continuous_const)

public lemma coeffA_rat (x : F) (i j) :
    coeffA F (algebraMap F _ x) i j = algebraMap ℚ _ (coeffQ F x i j) := c_rat ..

public lemma coeffA_split {E : Type} [Field E] [NumberField E]
    (x) (σ : F →ₐ[ℚ] E) (j) :
    ∑ i, algebraMap E _ (σ (basis F i)) *
      Adele.map (algebraMap ℚ E) (coeffA F x i j) =
      Adele.map σ.toRingHom x * algebraMap E _ (σ (basis F j)) := by
  have h := congrArg (Adele.map σ.toRingHom) (recovery F x j)
  have : σ.toRingHom.comp (algebraMap ℚ F) = algebraMap ℚ E := Subsingleton.elim ..
  simp only [map_sum, map_mul, ← Adele.map_comp, this, Adele.map_algebraMap] at h
  exact (Finset.sum_congr rfl fun _ _ => mul_comm ..).trans h


public lemma continuous_coeff {k : Type} [NontriviallyNormedField k] [LocalFld k]
    {ι : Type} [Finite ι] {w : ι → Place F} [∀ i, NormedAlgebra k (w i).Comp]
    (h : PlaceFamily ℚ k w) :
    Continuous (coeff F h) :=
  letI := Module.Finite.of_basis (h.basis (basis F))
  (coeff F h).toLinearMap.continuous_of_finiteDimensional

private lemma local_spec {k : Type} [NontriviallyNormedField k] [LocalFld k]
    {ι : Type} [Finite ι] {w : ι → Place F} [∀ i, NormedAlgebra k (w i).Comp]
    (h : PlaceFamily ℚ k w) (v : Place ℚ) [NormedAlgebra k v.Comp] (x : Adele F) (i j) :
    coeff F h (fun a => x (w a)) i j =
      v.standardRat k (c F x i j v) := by
  obtain ⟨l, _, hx⟩ := Adele.exists_coordTendsto x
  have hc : Continuous (fun y => coeff F h y i j) := by
    have := continuous_coeff F h
    fun_prop
  have ha := (hc.tendsto _).comp (tendsto_pi_nhds.mpr fun a => hx (w a))
  refine tendsto_nhds_unique_of_eventuallyEq ha
    (((v.standardRat_isometry k).continuous.tendsto _).comp (coord F hx i j v))
    (.of_forall fun y => ?_)
  change coeff F h (algebraMap F _ y) i j = v.standardRat k (c F _ i j v)
  rw [coeff_algebraMap, c_rat, Adele.algebraMap_apply]
  simp

public lemma coeffA_p (p : Nat.Primes) (x : Adele F) (i j) :
    coeffP F p (fun v => x v.1.toPlace) i j =
      Adele.padic p.val (coeffA F x i j) :=
  local_spec F _ (FinPlace.rat p.val).toPlace ..

public lemma coeffA_arch (x : Adele F) (i j) :
    coeffArch F (fun v => x v.toPlace) i j =
      Adele.real (coeffA F x i j) :=
  local_spec F _ (Place.infinite default) ..

end OAI.NumberTheory.Langlands.LatticeModifications.Rep
