module

public import OAI.NumberTheory.Vojta.Geometry.InvariantTheory.TensorInvariants
public import OAI.NumberTheory.Vojta.Geometry.Arc.LogCanonicalTensors
public import OAI.NumberTheory.Vojta.Geometry.Arc.FiltrationCriterion
import OAI.NumberTheory.Vojta.Geometry.Arc.Effectivity
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Concluding the arc argument

Combine positivity for prefixes with tensor weights.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Arc.Data
open Module
variable {k F ι α : Type} [Field k] [Field F] [Algebra k F] (S : Data k F ι α)

open InvariantTheory HeightFiltration

abbrev Frame := Basis (Fin S.r) F (Derivation k F F)

-- Adapt a generic full flag to local lattices.
structure Adapted (b : S.Frame) where
  c : S.V → S.Frame
  upper v : Upper b (c v)
  reg v i : S.Regular v.val (c v i)
  inv v i j : (c v).repr (S.e v.val i) j ∈ S.O' v

lemma adapted (git : TensorPrinciple) (b : S.Frame) : Nonempty (S.Adapted b) := by
  choose c h hi hr using fun v => git.triangulate (S.O' v) b (S.e v.val)
  exact ⟨c, h, hr, hi⟩

def det (b : S.Frame) : S.Cost := fun v => b.det (S.e v.val)

namespace Adapted

variable {S} {b : S.Frame} (C : S.Adapted b)

def diag (j : Fin S.r) : S.Cost := fun v => b.repr (C.c v j) j

lemma det_factor (p : S.Frame) :
    ∃ f : S.Cost, S.Pseudo f ∧ S.det p = (∏ j, C.diag j) * f := by
  let f : S.Cost := fun v => (C.c v).det (S.e v.val) * p.det b
  refine ⟨f, Eff.pseudo (S.eff f (b.det p) (b.isUnit_det p).ne_zero ?_), ?_⟩
  · intro v
    rw [show f v = _ from rfl, mul_assoc, p.det_mul_det, p.det_self, mul_one,
      Basis.det_apply, Matrix.det_apply']
    exact sum_mem fun _ _ => mul_mem (intCast_mem ..) (prod_mem fun _ _ => C.inv ..)
  · funext v
    have he : b.det (C.c v) = ∏ j, C.diag j v := by
      rw [Basis.det_apply, Matrix.det_of_isUpperTriangular]
      · rfl
      · exact fun i j h => C.upper v j i h
    rw [Pi.mul_apply, Finset.prod_apply, ← he]
    unfold f
    rw [← mul_assoc, b.det_mul_det, mul_comm, p.det_mul_det]
    rfl

variable (cheap : FiltrationDeterminantBound) [Finite ι] [CharZero F] (hN : 0 < S.N)
include cheap hN

-- Apply the distribution result to any prefix.
lemma lower (s : Finset (Fin S.r)) (hs : ∀ i j, i ≤ j → j ∈ s → i ∈ s) :
    S.Pseudo (∏ j ∈ s, C.diag j) := by
  let e := s.orderEmbOfFin rfl
  have he : Finset.map e.toEmbedding Finset.univ = s := s.map_orderEmbOfFin_univ rfl
  rw [← he, Finset.prod_map, Finset.prod_fn]
  refine S.pseudo_distribution cheap hN (b ∘ e) (b.linearIndependent.comp e e.injective)
    (fun v j => C.c v (e j)) (fun v j => C.reg v _)
    (fun v i j => b.repr (C.c v (e j)) (e i))
    (fun v i j hji => C.upper v _ _ (e.strictMono hji)) ?_
  intro v j
  let f := fun i => b.repr (C.c v (e j)) i • b i
  change _ = ∑ i, f (e.toEmbedding i)
  rw [← Finset.sum_map, he]
  rw [Finset.sum_subset (Finset.subset_univ s) (f := f)]
  · exact (b.sum_repr _).symm
  · intro i _ hi
    have hji := lt_of_not_ge (fun h => hi (hs i (e j) h (s.orderEmbOfFin_mem rfl j)))
    unfold f
    rw [C.upper v _ _ hji, zero_smul]

lemma layers (w : Fin S.r → ℕ) (hw : Monotone w) (m : ℕ) :
    S.Pseudo (∏ j, C.diag j ^ (m - w j)) := by
  have step (i : ℕ) :
      S.Pseudo (∏ j, if w j ≤ i then C.diag j else 1) := by
    rw [← Finset.prod_filter]
    apply C.lower cheap hN
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
      (fun j k hjk h => (hw (a := j) (b := k) hjk).trans h :
        ∀ j k, j ≤ k → w k ≤ i → w j ≤ i)
  have h := Pseudo.prod (s := Finset.range m) (fun i _ => step i)
  rw [Finset.prod_comm] at h
  convert h using 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Finset.prod_filter,
    show (Finset.range m).filter (fun i => w j ≤ i) = Finset.Ico (w j) m by
      ext; simp [and_comm],
    Finset.prod_const, Nat.card_Ico]

-- Therefore the full determinant to power m dominates the weighted
-- determinant cost if the weights are nondecreasing and ≤ m.
lemma weighted_factor (p : S.Frame) (w : Fin S.r → ℕ)
    (hw : Monotone w) (m : ℕ) (hm : ∀ j, w j ≤ m) :
    ∃ f : S.Cost, S.Pseudo f ∧ S.det p ^ m = (∏ j, C.diag j ^ w j) * f := by
  obtain ⟨g, hg, e⟩ := C.det_factor p
  refine ⟨_, (C.layers cheap hN w hw m).mul (hg.pow m), ?_⟩
  rw [e, mul_pow, ← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
  exact congrArg (· * _) (Finset.prod_congr rfl fun j _ => by
    rw [← pow_add, Nat.add_sub_of_le (hm j)])

end Adapted

lemma regular_cost (v : α) (d : Fin S.d → Derivation k F F)
    (hd : ∀ j, S.Regular v (d j)) :
    (S.h v ^ S.N)⁻¹ * S.t d ∈ S.O v := by
  rw [S.expand v, Finset.mul_sum]
  refine sum_mem fun i _ => ?_
  rw [mul_left_comm]
  simp only [← S.dlog_repr]
  exact mul_mem (prod_mem fun j _ => hd j _) (S.t_cost v i)

-- Here we evaluate the invariant theory constraint.
lemma certificate (c : Certificate (fun _ => S.r) S.t)
    (C : ∀ i, S.Adapted (c.basis i)) :
    S.Eff (((S.height ^ S.N)⁻¹) ^ c.m * ∏ i, ∏ j, (C i).diag j ^ c.w i j) := by
  apply S.eff _ c.q c.q_ne
  intro v
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, Finset.prod_apply]
  rw [mul_right_comm]
  exact c.mem (S.O' v) (fun i => (C i).c v) (fun i => (C i).upper v)
    ((S.h v.val ^ S.N)⁻¹) (fun j => S.regular_cost v.val _ (fun i => (C i).reg v _))

variable (git : TensorPrinciple) (cheap : FiltrationDeterminantBound) [Finite ι] [CharZero F]
  (hN : 0 < S.N) (p : S.Frame)
include git cheap hN

lemma det_pseudo : S.Pseudo (S.det p) := by
  obtain ⟨C⟩ := S.adapted git p
  obtain ⟨f, hf, e⟩ := C.det_factor p
  rw [e]
  exact (C.lower cheap hN _ (fun _ _ _ _ => Finset.mem_univ _)).mul hf

lemma tensor_pseudo : S.Pseudo ((S.height ^ S.N)⁻¹ * S.det p ^ S.d) := by
  have := Module.Finite.of_basis p
  have dim : finrank F (Derivation k F F) = S.r := by rw [finrank_eq_card_basis p, Fintype.card_fin]
  obtain ⟨c⟩ := git.exists_cert (fun _ => S.r) (fun _ => dim) S.t_ne
  let C i := (S.adapted git (c.basis i)).some
  have hm i j : c.w i j ≤ c.m := by
    rw [← c.w_sum i]
    exact Finset.single_le_sum (f := c.w i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  choose f hf e using fun i => (C i).weighted_factor cheap hN p (c.w i) (c.w_mono i) c.m (hm i)
  have he := Finset.prod_congr (s₁ := Finset.univ) rfl (fun i _ => e i)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib] at he
  apply Pseudo.root c.m_pos
  rw [mul_pow, pow_right_comm (S.det p), he, ← mul_assoc]
  exact (S.certificate c C).pseudo.mul (Pseudo.prod fun i _ => hf i)

end OAI.NumberTheory.Vojta.Geometry.Arc.Data

namespace OAI.NumberTheory.Vojta.Geometry.Arc

/-- Arc argument from the invariant theory and cheap-filtration lemmas. -/
public theorem arc (git : InvariantTheory.TensorPrinciple) (cheap : HeightFiltration.FiltrationDeterminantBound) : Claim := by
  intro k F ι α _ _ _ _ _ S a ha p
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  have hN : 0 < S.N := Nat.pos_of_ne_zero fun e => by rw [e, zero_mul] at ha; omega
  obtain ⟨m, c, hm, hc, h⟩ := S.eff_of_slope (S.det_pseudo git cheap hN p)
    (S.tensor_pseudo git cheap hN p) a ha
  exact ⟨m, c, hm, hc, fun v hv => h ⟨v, hv⟩⟩

end OAI.NumberTheory.Vojta.Geometry.Arc
