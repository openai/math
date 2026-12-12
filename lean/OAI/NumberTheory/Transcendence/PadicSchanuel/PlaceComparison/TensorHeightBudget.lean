module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison.TensorEncoding
public import OAI.NumberTheory.Transcendence.Arith.Geometry.Transfer
import OAI.NumberTheory.Transcendence.Schanuel.Places.TensorPowers
import OAI.NumberTheory.Transcendence.Schanuel.Places.ConicProfile

/-!
# Height budget for an encoded tensor

The archimedean, p-adic and remaining finite-place bounds on the encoded
vector give a global height budget for its tensor powers.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison

open Tensor OAI.NumberTheory.Transcendence.Schanuel ThermalPrice Places ProductFormula
open Real

variable {p : ℕ} [Fact p.Prime] {X : Type} [Fintype X] [Nonempty X] [DecidableEq X]

namespace TensorEncoding

variable (D : TensorEncoding p X)

/-- Desired arch log-cost. -/
@[expose] public def archHeight (σ : Arch) : ℝ :=
  D.m * log (eu (σ ∘ D.x)) + log D.t.d

lemma conjugates {ι : Type} [Finite ι] (z : ι → ℂ) (halg : ∀ i, IsAlgebraic ℚ (z i)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (σ : Arch) i, (Place.arch σ).abv (z i) ≤ c := by
  have fin : (⋃ i, (minpoly ℚ (z i)).rootSet ℂ).Finite := Set.finite_iUnion
    (fun i => Polynomial.rootSet_finite _ _)
  obtain ⟨c,hc⟩ := (fin.image norm).bddAbove
  refine ⟨max c 1, zero_lt_one.trans_le (le_max_right ..), fun σ i => ?_⟩
  change ‖σ (z i)‖ ≤ _
  refine (hc ⟨_,Set.mem_iUnion.mpr ⟨i,?_⟩,rfl⟩).trans (le_max_left ..)
  exact (isConjRoot_iff_mem_minpoly_rootSet (halg i).isIntegral).mp
    (minpoly.algEquiv_eq σ _).symm

public lemma eu_x_pos (σ : Arch) : 0 < eu (σ ∘ D.x) :=
  eu_pos (conjugated_ne σ D.nz)

lemma dominates : ∃ c : ℝ, ∀ σ : Arch, (Place.arch σ).lmax D.encodedVector ≤ D.archHeight σ + c := by
  obtain ⟨c,hc,b⟩ := conjugates
    (fun a : D.EncodedIndex × D.TagIndex => D.encodingRow a.1 a.2 * D.t.emit a.2.1)
    (fun a => (D.good _ _).1.mul (D.t.emit_int _).tower_top.isAlgebraic)
  refine ⟨log (Fintype.card D.TagIndex * c) - log D.t.d, fun σ => ?_⟩
  let w := Place.arch σ
  have norm : w.lmax D.x ≤ log (eu (σ ∘ D.x)) :=
    w.lmax_le D.nz (fun i => by rw [exp_log (D.eu_x_pos σ)]; exact norm_le_eu (σ ∘ D.x) i)
  refine w.lmax_le D.encodedVector_ne_zero fun a => (w.abv.sum_le _ _).trans ?_
  rw [archHeight, add_assoc, add_sub_cancel, exp_add, exp_log (by positivity),
    mul_comm (exp _), mul_assoc, ← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_
  rw [map_mul]
  refine (mul_le_mul_of_nonneg_left (D.norm_taggedTensor_le w i) (w.abv.nonneg _)).trans ?_
  rw [← mul_assoc, ← map_mul]
  exact mul_le_mul (b σ (a,i))
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left norm (Nat.cast_nonneg _)))
    (exp_pos _).le hc.le

lemma unpaid (v : AwayFinitePlace p) :
    (awayPlace v).lmax D.encodedVector ≤ D.m * (awayPlace v).lmax D.x := by
  refine (awayPlace v).lmax_le D.encodedVector_ne_zero fun a => ?_
  refine (v.val.nonarch.apply_sum_le_sup Finset.univ_nonempty).trans
    (Finset.sup'_le _ _ fun i _ => ?_)
  rw [map_mul]
  exact (mul_le_of_le_one_left (v.val.abv.nonneg _) ((D.good a i).2 v)).trans
    (D.norm_taggedTensor_fin_le v.val i)

lemma paid (σ : PadicAlgEquiv p) :
    (padicPlace σ).lmax D.encodedVector ≤ log (2 * p) - D.m * (D.b - D.f σ) := by
  obtain ⟨c,_,hc,mem⟩ := D.exists_atom σ
  have pos : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  refine (padicPlace σ).lmax_le D.encodedVector_ne_zero fun a => ?_
  have h := D.cost σ a mem
  have pair : (σ ∘ D.encodingRow a) ⬝ᵥ (σ ∘ D.taggedTensor) = σ (D.encodedVector a) :=
    (RingHom.map_dotProduct σ.toRingHom _ _).symm
  rw [dotProduct_smul, norm_smul, pair] at h
  change ‖σ (D.encodedVector a)‖ ≤ _
  rw [exp_sub, exp_log (by positivity), le_div_iff₀' (exp_pos _)]
  refine (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right h pos.le

lemma budget (c : ℝ) :
    D.μ.arch (fun σ => D.archHeight σ + c) +
      D.μ.toLaw.fin (fun v => (Place.fin v).lmax D.encodedVector) < c := by
  have lp := D.μ.paid_mono (.lmax D.encodedVector)
    ((PadicLogBounded.const (log (2 * p))).sub
      (((PadicLogBounded.const D.b).sub D.light).const_mul D.m)) D.paid
  have lu := D.μ.unpaid_mono (.lmax D.encodedVector)
    ((LogBoundedOn.lmax D.x).const_mul D.m) D.unpaid
  refine (add_le_add_right (add_le_add lp lu) _).trans_lt ?_
  simp only [archHeight, mean_add, mean_sub, mean_const_mul, D.μ.arch_const, D.μ.paid_const]
  linarith only [D.room]

/-- Cheap encoded vectors. The clause about σ and τ agreeing
on B will be used for paid expansions. -/
public structure HasHeightBound {n : ℕ} (g : (Fin n → D.EncodedIndex) → ℂ) : Prop where
  integral w : IsIntegral ℤ (g w)
  rep (σ : Arch) :
    ∃ (K : Type) (_ : Fintype K),
      Fintype.card K ≤ exp (n * (D.m * D.ε)) ∧
      ∃ (τ : K → Arch) (c : K → ℂ),
        (∀ k, c k ≠ 0 →
          (∀ a i, σ (D.encodingRow a i) = τ k (D.encodingRow a i)) ∧ ‖c k‖ ≤ exp (n * -D.archHeight (τ k))) ∧
        σ ∘ g = ∑ k, c k • tpow (τ k ∘ D.encodedVector) n

/-- HasBoundedTensorExpansion span at arch before decoding. -/
public lemma exists_tensor_mem_span [Arith.TransferLaws] :
    ∃ n : ℕ, 0 < n ∧ tpow D.encodedVector n ∈ Submodule.span ℂ {g | D.HasHeightBound g} := by
  obtain ⟨b,hb⟩ := D.dominates
  obtain ⟨t, tag⟩ := Coupling.tagged (fun x : D.EncodedIndex × D.TagIndex => D.encodingRow x.1 x.2)
  have sym (σ) : D.archHeight (Coupling.mirror σ) = D.archHeight σ := by
    have e : eu (Coupling.mirror σ ∘ D.x) = eu (σ ∘ D.x) := eu_conj (σ ∘ D.x)
    rw [archHeight, archHeight, e]
  obtain ⟨n,hn,h⟩ := ((Filter.eventually_gt_atTop 0).and
    (Coupling.packed_span t D.encodedVector D.μ.toLaw (f := fun σ => D.archHeight σ + b) (fun σ => by rw [sym])
      ((((ArchLogBounded.eu D.x).const_mul _).add (ArchLogBounded.const _)).add (ArchLogBounded.const _))
      hb (mul_pos (Nat.cast_pos.mpr D.length) D.pos) (D.budget b))).exists
  refine ⟨n,hn,Submodule.span_mono ?_ h⟩
  rintro g ⟨int,rep⟩
  refine ⟨int, fun σ => ?_⟩
  obtain ⟨K,_,_,size,τ,c,hc,r⟩ := rep σ
  refine ⟨K,inferInstance,size,τ,c,fun k hk => ⟨fun a i => ?_,?_⟩,r⟩
  · obtain ⟨φ,fixes,act⟩ := tag σ (τ k) (hc k hk).1
    exact (congrArg σ (fixes _ (mem_algebraicClosure_iff.mpr (D.good a i).1))).symm.trans
      (act (a,i))
  · rw [show -D.archHeight (τ k) = b - (D.archHeight (τ k) + b) by ring]
    exact (hc k hk).2

end TensorEncoding
end OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison
