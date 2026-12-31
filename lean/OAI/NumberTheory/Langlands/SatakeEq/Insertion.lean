module

public import OAI.NumberTheory.Langlands.PiBoxInsert
public import Mathlib.LinearAlgebra.ExteriorPower.Pairing
public import Mathlib.LinearAlgebra.Trace

import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-! Sum-of-insertions action on the alternating tensor. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.SatakeEq

open Module PiTensorProduct exteriorPower

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
  {n : ℕ}

local notation "W" => PiTensorProduct k (fun _ : Fin n ↦ V)
local notation "slot" => slotEnd (k := k) (fun _ : Fin n ↦ V)
local notation "ε" => toTensorPower k V n

/-- Product dual tester. -/
private def test : MultilinearMap k (fun _ : Fin n ↦ Dual k V) (Dual k W) :=
  TensorPower.multilinearMapToDual k V n

private lemma test_tprod (f : Fin n → Dual k V) (v : Fin n → V) :
    test f (tprod k v) = ∏ i, f i (v i) :=
  TensorPower.multilinearMapToDual_apply_tprod ..

private lemma test_wedge (b : Basis (Fin n) k V) :
    test (fun i ↦ b.coord i) (ε (ιMulti k n b)) = 1 := by
  change alternatingMapToDual k V n _ (ιMulti k n b) = _
  rw [alternatingMapToDual_apply_ιMulti, ← Matrix.det_one (n := Fin n)]
  congr 1
  ext i j
  simp [Matrix.one_apply, Finsupp.single_apply]

private lemma wedge_ne (b : Basis (Fin n) k V) : ιMulti k n b ≠ 0 := by
  intro h
  have e := test_wedge b
  rw [h,map_zero,map_zero] at e
  exact zero_ne_one e

private lemma wedge_update (b : Basis (Fin n) k V) (i : Fin n) (x : V) :
    ιMulti k n (Function.update (⇑b) i x) = b.coord i x • ιMulti k n b := by
  conv_lhs => rw [← b.sum_repr x]
  rw [AlternatingMap.map_update_sum]
  simp_rw [AlternatingMap.map_update_smul]
  rw [Finset.sum_eq_single i, Function.update_eq_self]
  · rfl
  · intro j _ ne
    rw [AlternatingMap.map_eq_zero_of_eq _ _ (by simp [ne]) ne, smul_zero]
  · simp

private lemma insert_wedge (v : Fin n → V) (A : End k V) :
    ∑ i, slot i A (ε (ιMulti k n v)) =
      ∑ j, ε (ιMulti k n (Function.update v j (A (v j)))) := by
  simp_rw [toTensorPower_apply_ιMulti, map_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  refine Fintype.sum_equiv σ _ _ fun i ↦ ?_
  rw [Units.smul_def, map_zsmul, Units.smul_def, slotEnd_tprod]
  congr 2
  funext j
  obtain rfl|hne := eq_or_ne j i
  · simp
  · simp [hne]

variable [Module.Finite k V]

theorem exists_wedge (d : finrank k V = n) : ∃ w : ⋀[k]^n V, w ≠ 0 :=
  ⟨_,wedge_ne (finBasisOfFinrankEq k V d)⟩

private lemma wedge_span (d : finrank k V = n) {w : ⋀[k]^n V} (hw : w ≠ 0) (x) :
    ∃ c : k, c • w = x :=
  Submodule.mem_span_singleton.mp
    (by rw [(finrank_eq_one_iff_of_nonzero w hw).mp (by rw [exteriorPower.finrank_eq,d]; simp)]
        trivial)

theorem tensor_ne (d : finrank k V = n) {w : ⋀[k]^n V} (hw : w ≠ 0) : ε w ≠ 0 := by
  let b := finBasisOfFinrankEq k V d
  obtain ⟨c,hc⟩ := wedge_span d hw (ιMulti k n b)
  intro h
  have e := test_wedge b
  rw [← hc,map_smul,h,smul_zero,map_zero] at e
  exact zero_ne_one e

theorem insert_trace (d : finrank k V = n) (w : ⋀[k]^n V) (A : End k V) :
    ∑ i, slot i A (ε w) = LinearMap.trace k V A • ε w := by
  let b := finBasisOfFinrankEq k V d
  obtain ⟨c,rfl⟩ := wedge_span d (wedge_ne b) w
  simp_rw [map_smul]
  rw [← Finset.smul_sum, insert_wedge]
  simp_rw [wedge_update, map_smul]
  rw [← Finset.sum_smul, smul_comm, LinearMap.trace_eq_matrix_trace k b]
  simp [Matrix.trace, LinearMap.toMatrix_apply]

private lemma test_zero (x : W) (h : ∀ f, test f x = 0) : x = 0 := by
  let b := finBasis k V
  let B := Basis.piTensorProduct (fun _ : Fin n ↦ b)
  have e s : B.coord s = test (fun i ↦ b.coord (s i)) := by
    ext v
    simp [B, Basis.piTensorProduct_repr_tprod_apply, test_tprod]
  apply B.repr.injective
  ext s
  change B.coord s x = B.coord s 0
  rw [e,h,map_zero]

omit [Module.Finite k V] in
private lemma test_slot (x : W) (f : Fin n → Dual k V) (i : Fin n) (A : End k V) :
    test f (slot i A x) = test (Function.update f i ((f i).comp A)) x := by
  refine DFunLike.congr_fun (show (test f).comp (slot i A) = _ from ?_) x
  ext v
  simp only [LinearMap.compMultilinearMap_apply]
  rw [LinearMap.comp_apply, slotEnd_tprod, test_tprod, test_tprod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  obtain rfl|h := eq_or_ne j i
  · simp
  · simp [h]

omit [Module.Finite k V] in
private lemma test_rank (x : W) (f : Fin n → Dual k V) (i : Fin n) (u : V) (ℓ : Dual k V) :
    test f (slot i (ℓ.smulRight u) x) = f i u * test (Function.update f i ℓ) x := by
  have e : (f i).comp (ℓ.smulRight u) = f i u • ℓ := by ext; simp [mul_comm]
  rw [test_slot, e, MultilinearMap.map_update_smul, LinearMap.smul_apply, smul_eq_mul]

private lemma annihilator (d : finrank k V = n) (f : Fin n → Dual k V) (i : Fin n) :
    ∃ u ≠ (0 : V), ∀ j ≠ i, f j u = 0 := by
  let L := LinearMap.pi (fun j : {j // j ≠ i} ↦ f j)
  have ne : LinearMap.ker L ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [d, finrank_fintype_fun_eq_card, Fintype.card_subtype_compl]
    simp
    have := i.isLt
    omega
  obtain ⟨u, hu, hu'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  exact ⟨u, hu', fun j h ↦ congr_fun (LinearMap.mem_ker.mp hu) ⟨j,h⟩⟩

/-- No relations amongst different slots as the inserted operator varies. -/
theorem slot_family_zero (d : finrank k V = n) (x : Fin n → W)
    (h : ∀ A, ∑ i, slot i A (x i) = 0) (i) : x i = 0 := by
  refine test_zero _ fun f ↦ ?_
  obtain ⟨u,hu,e⟩ := annihilator d f i
  obtain ⟨g,hg⟩ := Projective.exists_dual_eq_one k hu
  have eq := congrArg (test (Function.update f i g)) (h ((f i).smulRight u))
  rw [map_zero, map_sum] at eq
  simp_rw [test_rank] at eq
  rw [Finset.sum_eq_single i, Function.update_self, hg, one_mul,
    Function.update_idem, Function.update_eq_self] at eq
  · exact eq
  · intro j _ ne
    rw [Function.update_of_ne ne, e j ne, zero_mul]
  · simp

private lemma insert_zero (b : Basis (Fin n) k V) (d : finrank k V = n) (x : W)
    (h : ∀ A, ∑ i, slot i A x = LinearMap.trace k V A • x)
    (hh : test (fun i ↦ b.coord i) x = 0) : x = 0 := by
  have alt (f : Fin n → Dual k V) (i j) (he : f i = f j) (hne : i ≠ j) :
      test f x = 0 := by
    obtain ⟨u,hu,e⟩ := annihilator d f i
    have z l : f l u = 0 := by
      obtain rfl|ne := eq_or_ne l i
      · rw [he]; exact e _ hne.symm
      · exact e l ne
    obtain ⟨g,hg⟩ := Projective.exists_dual_eq_one k hu
    have eq := congrArg (test f) (h (g.smulRight u))
    rw [LinearMap.trace_smulRight,hg,one_smul,map_sum] at eq
    simpa [test_rank,z] using eq.symm
  let F : AlternatingMap k (Dual k V) k (Fin n) := {
    (Dual.eval k W x).compMultilinearMap test with
    map_eq_zero_of_eq' := alt
  }
  have hh' : F b.dualBasis = 0 := by
    have e : ⇑b.dualBasis = fun i ↦ b.coord i := by ext; simp
    rw [e]
    exact hh
  have ff : F = 0 :=
    (AlternatingMap.eq_smul_basis_det b.dualBasis F).trans (by rw [hh',zero_smul])
  exact test_zero _ fun f ↦ DFunLike.congr_fun ff f

/-- Insertion-trace equation characterizes the alternating line. -/
theorem alt_of_insert (d : finrank k V = n) (x : W)
    (h : ∀ A, ∑ i, slot i A x = LinearMap.trace k V A • x)
    (w : ⋀[k]^n V) (hw : w ≠ 0) :
    ∃ c : k, x = c • ε w := by
  let b := finBasisOfFinrankEq k V d
  let c := test (fun i ↦ b.coord i) x
  have e : x = c • ε (ιMulti k n b) := by
    refine sub_eq_zero.mp (insert_zero b d _ (fun A ↦ ?_) ?_)
    · simp_rw [map_sub, Finset.sum_sub_distrib, h, map_smul, ← Finset.smul_sum,
        insert_trace d]
      rw [smul_comm c, smul_sub]
    · rw [map_sub, map_smul, test_wedge, smul_eq_mul, mul_one, sub_self]
  obtain ⟨a,ha⟩ := wedge_span d hw (ιMulti k n b)
  rw [← ha,map_smul,smul_smul] at e
  exact ⟨_,e⟩

end OAI.NumberTheory.Langlands.SatakeEq
