module

public import OAI.NumberTheory.Langlands.SU2.Sym

/-!
# Irreducibility of the symmetric powers

The torus weights have multiplicity one; and a fixed rotation ("mixer")
connects each basis vector to the first and vice versa.
-/

public section

noncomputable section

open OAI.LinearAlgebra.Langlands

namespace OAI.NumberTheory.Langlands.FRep

open Module

section Criterion

variable {k : Type} [Field k] {G : Type*} [Group G]
variable {ι : Type} [Fintype ι]

theorem simple_of_mixer (X : FRep k G) (b : Basis ι k X)
    (sep : ∀ i j : ι, i ≠ j → ∃ (g : G) (r : ι → k),
      (∀ t, X.ρ g (b t) = r t • b t) ∧ r i ≠ r j)
    (i₀ : ι) (m : G)
    (h₁ : ∀ i, b.repr (X.ρ m (b i)) i₀ ≠ 0)
    (h₂ : ∀ i, b.repr (X.ρ m (b i₀)) i ≠ 0) :
    X.Simple := by
  classical
  have : Nontrivial X.Subrep :=
    ⟨⟨⊥, ⊤, fun h => b.ne_zero i₀ (by
      have hmem : b i₀ ∈ (⊥ : X.Subrep) := h.symm ▸ (show b i₀ ∈ (⊤ : X.Subrep) from True.intro)
      exact hmem)⟩⟩
  constructor
  intro S
  have pick {x : X} (hx : x ∈ S) {i : ι} (hi : b.repr x i ≠ 0) : b i ∈ S := by
    have kill (s : Finset ι) (hs : i ∉ s) :
        ∃ y ∈ S, b.repr y i ≠ 0 ∧ ∀ j ∈ s, b.repr y j = 0 := by
      induction s using Finset.induction_on with
      | empty => exact ⟨x, hx, hi, by simp⟩
      | @insert j s _ ih =>
        simp only [Finset.mem_insert, not_or] at hs
        obtain ⟨y, hy, hn, hz⟩ := ih hs.2
        obtain ⟨g, r, hg, hne⟩ := sep i j hs.1
        have ext (l : ι) :
            (b.coord l).comp (X.ρ g) = r l • b.coord l := by
          apply b.ext
          intro t
          by_cases h : t = l <;> simp [hg, h]
        have eq (l : ι) :
            b.repr (X.ρ g y - r j • y) l = (r l - r j) * b.repr y l := by
          simp only [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, sub_mul]
          rw [sub_left_inj]
          exact LinearMap.congr_fun (ext l) y
        refine ⟨_, S.toSubmodule.sub_mem (S.apply_mem_toSubmodule g hy)
          (S.toSubmodule.smul_mem (r j) hy), by rw [eq]; exact mul_ne_zero (sub_ne_zero.mpr hne) hn, ?_⟩
        intro l hl
        rw [eq]
        rcases Finset.mem_insert.mp hl with rfl | h
        · simp
        · rw [hz l h, mul_zero]
    obtain ⟨y, hy, hn, hz⟩ := kill (Finset.univ.erase i) (Finset.notMem_erase _ _)
    have eq : y = b.repr y i • b i := by
      nth_rw 1 [← b.sum_repr y]
      apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      intro j hj hne
      rw [hz j (Finset.mem_erase.mpr ⟨hne, hj⟩), zero_smul]
    rw [eq] at hy
    exact (S.toSubmodule.smul_mem_iff hn).mp hy
  by_cases h : ∀ x ∈ S, ∀ i, b.repr x i = 0
  · left
    exact bot_unique fun x hx =>
      show x = 0 from b.repr.injective (by ext i; simp [h x hx])
  push Not at h
  right
  obtain ⟨x, hx, i, hi⟩ := h
  have hi₀ := pick (S.apply_mem_toSubmodule m (pick hx hi)) (h₁ i)
  refine top_unique (fun y _ => ?_)
  rw [← b.sum_repr y]
  exact S.toSubmodule.sum_mem fun j _ =>
    S.toSubmodule.smul_mem _ (pick (S.apply_mem_toSubmodule m hi₀) (h₂ j))

end Criterion
end OAI.NumberTheory.Langlands.FRep

namespace OAI.NumberTheory.Langlands.SymmetricPower
open _root_.SymmetricPower
open scoped TensorProduct
open Module

variable {k : Type} [Field k]
variable {M : Type*} [AddCommGroup M] [Module k M]
variable {α : Type} [Fintype α] (b : Basis α k M) {n : ℕ}

open Classical in
lemma repr_map_basis (f : M →ₗ[k] M) (x : Fin n → α) (s : Sym α n) :
    (basis b n).repr (map (Fin n) f (basis b n (Sym.ofTuple x))) s =
      ∑ y : Fin n → α with Sym.ofTuple y = s, ∏ i, b.repr (f (b (x i))) (y i) := by
  let c i := b.repr (f (b (x i)))
  let B := basis b n
  change B.coord s (map (Fin n) f (basis b n (Sym.ofTuple x))) = _
  rw [basis_ofTuple, map_tprod,
    show (fun i => f ((b ∘ x) i)) = fun i => ∑ a, c i a • b a from
      funext fun i => (b.sum_repr _).symm,
    MultilinearMap.map_sum, map_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro y _
  rw [MultilinearMap.map_smul_univ, map_smul]
  change _ • (B.coord s) (SymmetricPower.tprod k (b ∘ y)) = _
  rw [← basis_ofTuple]
  simp [B, c, Finsupp.single_apply]

lemma mixer (f : M →ₗ[k] M) (a : α)
    (h₁ : ∀ i, b.repr (f (b i)) a ≠ 0)
    (h₂ : ∀ i, b.repr (f (b a)) i ≠ 0)
    [CharZero k] (s : Sym α n) :
    let t : Sym α n := Sym.ofTuple (fun _ => a)
    (basis b n).repr (map (Fin n) f (basis b n s)) t ≠ 0 ∧
    (basis b n).repr (map (Fin n) f (basis b n t)) s ≠ 0 := by
  classical
  obtain ⟨x, rfl⟩ := Sym.ofTuple_surjective s
  constructor
  · rw [repr_map_basis, Finset.sum_eq_single_of_mem (fun _ => a) (by simp)]
    · exact Finset.prod_ne_zero_iff.mpr (fun i _ => h₁ _)
    · intro y hy hne
      obtain ⟨e, rfl⟩ := Sym.ofTuple_eq_iff.mp (Finset.mem_filter.mp hy).2
      exact (hne rfl).elim
  · let c i := b.repr (f (b a)) i
    let S := Finset.univ.filter (fun y => Sym.ofTuple y = Sym.ofTuple x)
    have hx : S.Nonempty := ⟨x, by simp [S]⟩
    rw [repr_map_basis, show (∑ y ∈ S, ∏ i, c (y i)) = ∑ _y ∈ S, ∏ i, c (x i) from ?_,
      Finset.sum_const, nsmul_eq_mul]
    · exact mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hx).ne')
        (Finset.prod_ne_zero_iff.mpr (fun i _ => h₂ _))
    · apply Finset.sum_congr rfl
      intro y hy
      obtain ⟨e, rfl⟩ := Sym.ofTuple_eq_iff.mp (Finset.mem_filter.mp hy).2
      exact Equiv.prod_comp e (c ∘ x)

end OAI.NumberTheory.Langlands.SymmetricPower

namespace OAI.NumberTheory.Langlands.SU2

private lemma exists_ne (a b : ℤ) (hne : a ≠ b) :
    ∃ z : Circle, (z : ℂ) ^ a ≠ (z : ℂ) ^ b := by
  let θ : ℝ := Real.pi / (a - b : ℝ)
  use Circle.exp θ
  intro h
  have bad : Circle.exp θ ^ (a-b) = 1 := by
    rw [zpow_sub, ← div_eq_mul_inv, div_eq_one]
    exact Circle.ext h
  rw [← Circle.exp_intCast_mul, Int.cast_sub,
    mul_div_cancel₀ Real.pi (sub_ne_zero.mpr (by exact_mod_cast hne))] at bad
  exact Circle.exp_pi_ne_one bad

open Matrix

private lemma exists_mixer :
    ∃ u, ∀ i j, stdBasis.repr (std.ρ u (stdBasis i)) j ≠ 0 := by
  let u : SU2 := ⟨⟨3/5, 0, 4/5, 0⟩, of_normSq (by norm_num [Quaternion.normSq_def'])⟩
  refine ⟨u, fun i j => ?_⟩
  rw [std_ρ]
  change (Pi.basisFun ℂ (Fin 2)).repr
    (Matrix.toLin' (emb u) (Pi.basisFun ℂ (Fin 2) i)) j ≠ 0
  simp only [Pi.basisFun_repr, Pi.basisFun_apply, toLin'_apply,
    mulVec_single_one, emb_eq]
  intro h
  have := congrArg Complex.re h
  fin_cases i <;> fin_cases j <;> norm_num [u] at this

open _root_.SymmetricPower SymmetricPower

theorem simple_sym (n : ℕ) : (sym n).Simple := by
  classical
  obtain ⟨u, hu⟩ := exists_mixer
  have hm (s : Sym (Fin 2) n) :=
    mixer stdBasis (std.ρ u) 0 (fun i => hu i 0) (hu 0) s
  refine FRep.simple_of_mixer (sym n) (basis stdBasis n) ?_ (Sym.ofTuple (fun _ => 0)) u
    (fun s => (hm s).1) (fun s => (hm s).2)
  let e := Equiv.ofBijective _ (binaryIndex_bijective n)
  let w (s : Sym (Fin 2) n) : ℤ := n - 2 * (e.symm s).val
  intro i j h
  have hw : w i ≠ w j := by
    intro hw
    apply h
    exact e.symm.injective (Fin.ext (by unfold w at hw; omega))
  obtain ⟨z, hz⟩ := exists_ne _ _ hw
  refine ⟨torus z, fun s => (z : ℂ) ^ w s, ?_, hz⟩
  intro s
  have he : basis stdBasis n s = symBasis n (e.symm s) := by
    change _ = binaryBasis stdBasis n _
    rw [binaryBasis_apply, show binaryIndex (e.symm s) = s from e.apply_symm_apply s]
  erw [he]
  exact sym_torus n z _

end OAI.NumberTheory.Langlands.SU2
