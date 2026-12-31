module

public import OAI.NumberTheory.Langlands.FRep.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.TranslatesCoefficient
import OAI.NumberTheory.Langlands.FRep.FRepDensity
import OAI.NumberTheory.Langlands.FRep.FRepFactors
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Polynomial losses in the character second moment

Cauchy-Schwarz for multiplicities; Jacobson density bounds total squared simple
dimensions by dimension of character-translates. For tensor powers that dimension
is at most polynomial.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source

open FRep
open Module (finrank)

variable {k G : Type} [Field k] [Group G]

lemma density_cost [IsAlgClosed k] {f : G → k} (hf : FiniteTranslates f)
    {I : Type*} [Fintype I] (R : I → FRep k G) (m : I → k) (hn : ∀ i, m i ≠ 0)
    (hs : ∀ i, (R i).Simple) (hp : Pairwise fun i j ↦ ¬(R i).Iso (R j))
    (he : f = ∑ i, m i • (R i).char) :
    ∑ i, (R i).dim ^ 2 ≤ finrank k (translateSpan f) := by
  classical
  let pack : (∀ i, Module.End k (R i)) →ₗ[k] G → k := {
    toFun := fun x g ↦ ∑ i, m i * LinearMap.trace _ _ ((R i).ρ g * x i)
    map_add' := by intros; ext; simp [mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intros; ext
      simp [Finset.mul_sum, mul_left_comm] }
  have pmem (x) : pack x ∈ translateSpan f := by
    suffices ⊤ ≤ (translateSpan f).comap pack from this (show x ∈ (⊤ : Submodule k _) from trivial)
    rw [← span_range_simple R hs hp]
    refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun g ↦ ?_)
    have : pack (fun i ↦ (R i).ρ g) = rightTranslate g f := by
      ext
      simp [pack, rightTranslate_apply, he, char]
    change pack _ ∈ translateSpan f
    exact this.symm ▸ rightTranslate_mem f g
  have inj : Function.Injective pack := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    let test : (∀ i, Module.End k (R i)) →ₗ[k] k := {
      toFun := fun y ↦ ∑ i, m i * LinearMap.trace _ _ (y i * x i)
      map_add' := by intros; simp [add_mul, mul_add, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum, mul_left_comm] }
    have hz : ⊤ ≤ LinearMap.ker test := by
      rw [← span_range_simple R hs hp]
      exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun g ↦ congr_fun hx g)
    ext i v
    apply (Module.forall_dual_apply_eq_zero_iff k _).mp
    intro a
    let y : ∀ i, Module.End k (R i) := Pi.single i (a.smulRight v)
    have e : test y = 0 := hz (Submodule.mem_top)
    change ∑ i, m i * LinearMap.trace _ _ (y i * x i) = 0 at e
    rw [Fintype.sum_eq_single i (by intro j h; simp [y, h])] at e
    have ee : y i * x i = (a.comp (x i)).smulRight v := by
      rw [show y i = _ from Pi.single_eq_same ..]; rfl
    rw [ee, LinearMap.trace_smulRight] at e
    exact (mul_eq_zero.mp e).resolve_left (hn i)
  have : FiniteDimensional k (translateSpan f) := hf
  have t := LinearMap.finrank_le_finrank_of_injective (f := pack.codRestrict _ pmem)
    (fun _ _ h ↦ inj (congrArg Subtype.val h))
  simpa [Module.finrank_pi_fintype, Module.finrank_linearMap, dim, Module.End, sq] using t

lemma loss [CharZero k] [IsAlgClosed k] (X : FRep k G) (hx : X.Semisimple) :
    X.dim ^ 2 ≤ X.homDim X * finrank k (translateSpan X.char) := by
  classical
  let s := X.factors.toFinset
  let R : s → FRep k G := fun i ↦ i.val.out
  let m : s → ℕ := fun i ↦ X.factors.count i.val
  have e : X.cl = ∑ i : s, m i • (R i).cl := by
    have dec : ∑ i : s, m i • ({i.val} : Multiset _) = X.cl.factors := by
      unfold m s
      rw [Class.factors_cl]
      simpa using Finset.sum_attach X.factors.toFinset
        (fun i ↦ X.factors.count i • ({i} : Multiset _)) |>.trans
        X.factors.toFinset_sum_count_nsmul_eq
    have ss : X.cl.Semisimple := by simpa
    simpa [R, -Class.factors_cl, ss.ofFactors_factors] using congrArg Class.ofFactors dec.symm
  have d : ∑ i, m i * (R i).dim = X.dim := by
    simpa [-nsmul_eq_mul, Nat.cast_smul_eq_nsmul, Class.dim_sum] using congrArg Class.dim e.symm
  have h : ∑ i, m i ^ 2 = X.homDim X := by
    have hom (i : s) : (R i).homDim X = m i := (hx.count_eq_homDim _).symm
    simpa [-nsmul_eq_mul, Nat.cast_smul_eq_nsmul, Class.homDim_sum_left, sq, hom] using
      congrArg (Class.homDim · X.cl) e.symm
  rw [← h, ← d]
  refine (Finset.sum_mul_sq_le_sq_mul_sq ..).trans (Nat.mul_le_mul_left _
    (density_cost X.finiteTranslates_char R (fun i ↦ ↑(m i)) ?_ ?_ ?_ ?_))
  · intro i
    have : 0 < m i := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp i.prop)
    exact_mod_cast this.ne'
  · exact fun i ↦ i.val.simple_out
  · intro i j ne iso
    apply ne
    exact Subtype.ext (Irr.ext (by simpa [R] using iso.cl))
  · simpa [-nsmul_eq_mul, Nat.cast_smul_eq_nsmul, Class.char_sum] using congrArg Class.char e

lemma cost_pow {f : G → k} (hf : FiniteTranslates f) (m : ℕ) :
    finrank k (translateSpan (f ^ m)) ≤ (m + 1) ^ finrank k (translateSpan f) := by
  classical
  have : FiniteDimensional k (translateSpan f) := hf
  let D := finrank k (translateSpan f)
  let b := Module.finBasis k (translateSpan f)
  let x : Fin D → G → k := fun i ↦ (b i).val
  let mono (e : Fin D → ℕ) : G → k := ∏ i, x i ^ e i
  let mons (e : Fin D → Fin (m + 1)) := mono (fun i ↦ (e i).val)
  let S := Submodule.span k (Set.range mons)
  have bd : finrank k S ≤ (m + 1) ^ D := by
    simpa [Set.finrank, S] using finrank_range_le_card (R := k) mons
  have : FiniteDimensional k S := FiniteDimensional.span_of_finite _ (Set.finite_range _)
  refine le_trans (Submodule.finrank_mono ?_) bd
  apply translateSpan_le.mpr
  intro g
  let y : translateSpan f := ⟨_, rightTranslate_mem f g⟩
  have key (n : ℕ) (e : Fin D → ℕ) (h : ∀ i, n + e i ≤ m) : y.val ^ n * mono e ∈ S := by
    induction n generalizing e with
    | zero =>
      rw [pow_zero, one_mul]
      exact Submodule.subset_span ⟨fun i ↦ ⟨e i, by have := h i; omega⟩, rfl⟩
    | succ n ih =>
      have ex : y.val = ∑ i, b.repr y i • x i := by
        simpa [x, -Module.Basis.sum_repr] using congrArg Subtype.val (b.sum_repr y).symm
      rw [pow_succ]
      nth_rw 2 [ex]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Submodule.sum_mem _ (fun i _ ↦ ?_)
      let e' (j : Fin D) := (if i = j then 1 else 0) + e j
      have eq : x i * mono e = mono e' := by
        simp only [mono, e', pow_add, Finset.prod_mul_distrib]
        simp [pow_ite, D]
      rw [mul_assoc, smul_mul_assoc, mul_smul_comm, eq]
      refine Submodule.smul_mem _ _ (ih _ ?_)
      intro j
      have := h j
      dsimp [e']
      split <;> omega
  change y.val ^ m ∈ S
  simpa [mono] using key m (fun _ ↦ 0) (by simp)

public theorem cost [CharZero k] [IsAlgClosed k] (X : FRep k G) :
    ∃ D : ℕ, ∀ (n : ℕ) (Y : FRep k G), Y.char = X.char ^ n → Y.Semisimple →
      Y.dim ^ 2 ≤ Y.homDim Y * (n + 1) ^ D := by
  refine ⟨finrank k (translateSpan X.char), fun n Y e hy ↦
    (loss Y hy).trans (Nat.mul_le_mul_left _ ?_)⟩
  rw [e]
  exact cost_pow X.finiteTranslates_char n

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source
