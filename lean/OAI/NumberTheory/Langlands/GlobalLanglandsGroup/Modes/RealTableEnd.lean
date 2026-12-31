module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Modes.Copies
public import Mathlib.Algebra.QuaternionBasis
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Real division algebras for the three cases in ze:real.
Use the orthonormal image basis, followed by quaternion algebra identities. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Modes

open Representation Module
open scoped RealInnerProductSpace

variable {G D : Type*} [Group G] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  (τ : Representation ℝ G D)

local notation "E" => IntertwiningMap τ τ

private abbrev ringEnd : Ring E where
  __ := (inferInstance : Semiring E)
  __ := (inferInstance : AddCommGroup E)

private lemma clifford {ι : Type} (u : ι) (g : ι → E) (he : g u = 1)
    (hn : ∀ i x, ‖g i x‖ = ‖x‖) (ho : ∀ ⦃i j⦄, i ≠ j → ∀ x, ⟪g i x, g j x⟫ = 0) :
    (∀ ⦃i⦄, i ≠ u → g i * g i = -1) ∧
    (∀ ⦃i j⦄, i ≠ u → j ≠ u → i ≠ j → g i * g j = -(g j * g i)) := by
  have op {i j} (h : i ≠ j) (x y) : ⟪g i x, g j y⟫ = -⟪g j x, g i y⟫ := by
    have e := ho h (x + y)
    rw [map_add, map_add, inner_add_left, inner_add_right, inner_add_right, ho h,
      ho h, zero_add, add_zero, ← real_inner_comm (g i y)] at e
    exact eq_neg_of_add_eq_zero_left e
  have sk {i} (hi : i ≠ u) (x y) : ⟪g i x, y⟫ = -⟪x, g i y⟫ :=
    (he ▸ op hi x y : ⟪g i x, (1 : E) y⟫ = -⟪(1 : E) x, g i y⟫)
  constructor
  · intro i hi
    ext x
    apply ext_inner_right ℝ
    intro y
    let l : D →ₗᵢ[ℝ] D := ⟨(g i).toLinearMap, hn i⟩
    simp [sk hi (g i x), show ⟪g i x, g i y⟫ = _ from l.inner_map_map x y]
  · intro i j hi hj h
    ext x
    apply ext_inner_right ℝ
    intro y
    change ⟪g i (g j x), y⟫ = ⟪-(g j (g i x)), y⟫
    rw [inner_neg_left, sk hi, sk hj (g i x), op h, neg_neg]

private lemma ray (x : D) (hx : x ≠ 0) : ∃ y : D, ‖y‖ = 1 ∧ ∃ r : ℝ, x = r • y :=
  ⟨‖x‖⁻¹ • x, by simp [norm_smul, hx], ‖x‖, by simp [smul_smul, hx]⟩

variable [FiniteDimensional ℝ D] [Nontrivial D] [τ.IsIrreducible]
  (hu : ∀ g x, ‖τ g x‖ = ‖x‖)

include hu in
private lemma generators {n : ℕ} [NeZero n] (h : finrank ℝ E = n) :
    ∃ g : Fin n → E, (∀ ⦃i⦄, i ≠ 0 → g i * g i = -1) ∧
    (∀ ⦃i j⦄, i ≠ 0 → j ≠ 0 → i ≠ j → g i * g j = -(g j * g i)) := by
  subst n
  obtain ⟨b,hb⟩ := real_basis hu hu
  have hn (i) (x) : ‖b i x‖ = ‖x‖ := by
    rcases eq_or_ne x 0 with rfl|h
    · simp
    obtain ⟨y,hy,r,rfl⟩ := ray x h
    rw [map_smul, norm_smul, (hb _ hy).norm_eq_one i, norm_smul, hy]
  have ho {i j} (h : i ≠ j) (x) : ⟪b i x, b j x⟫ = 0 := by
    rcases eq_or_ne x 0 with rfl|hx
    · simp
    obtain ⟨y,hy,r,rfl⟩ := ray x hx
    have hy' : ⟪b i y, b j y⟫ = 0 := (hb _ hy).inner_eq_zero h
    simp [inner_smul_left, inner_smul_right, hy']
  let l : D →ₗᵢ[ℝ] D := ⟨(b 0).toLinearMap, hn 0⟩
  let e := (b 0).ofBijective ⟨l.injective,
    l.toLinearMap.injective_iff_surjective.mp l.injective⟩
  refine ⟨fun i => b i * e.symm.toIntertwiningMap, clifford τ 0 _ ?_ ?_ (fun _ _ h x => ho h _)⟩
  · ext x
    exact e.apply_symm_apply x
  · intro i x
    show ‖b i (e.symm x)‖ = ‖x‖
    rw [hn, ← hn 0]
    exact congrArg Norm.norm (e.apply_symm_apply x)

omit [τ.IsIrreducible] in
private lemma iso {A : Type} [DivisionRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {n : ℕ} (h : finrank ℝ A = n)
    (w : finrank ℝ E = n → Nonempty (A →ₐ[ℝ] E)) :
    (finrank ℝ E = n) ↔ Nonempty (A ≃ₐ[ℝ] E) := by
  obtain ⟨x,hx⟩ := exists_ne (0 : D)
  have : Nontrivial E := ⟨1, 0, fun h => hx (DFunLike.congr_fun h x)⟩
  subst n
  refine ⟨fun he => ?_,
    fun ⟨g⟩ => g.toLinearEquiv.finrank_eq.symm⟩
  obtain ⟨f⟩ := w he
  refine ⟨.ofBijective f ⟨f.toRingHom.injective, ?_⟩⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := f.toLinearMap) he.symm).mp f.toRingHom.injective

include hu in
/-- Reading off the algebra types in `RealCounts.table`. -/
public theorem end_algebra :
    (finrank ℝ E = 1 ↔ Nonempty (ℝ ≃ₐ[ℝ] E)) ∧
    (finrank ℝ E = 2 ↔ Nonempty (ℂ ≃ₐ[ℝ] E)) ∧
    (finrank ℝ E = 4 ↔ Nonempty (Quaternion ℝ ≃ₐ[ℝ] E)) := by
  let := ringEnd τ
  refine ⟨iso τ (by simp) (fun _ => ⟨Algebra.ofId _ _⟩), iso τ (by simp) ?_,
    iso τ Quaternion.finrank_eq_four ?_⟩
  · intro h
    obtain ⟨g,sq,_⟩ := generators τ hu h
    exact ⟨Complex.lift ⟨g 1, sq (by decide)⟩⟩
  · intro h
    obtain ⟨g,sq,sk⟩ := generators τ hu h
    let b : QuaternionAlgebra.Basis E (-1:ℝ) 0 (-1) := {
      i := g 1
      j := g 2
      k := g 1 * g 2
      i_mul_i := by rw [sq (by decide)]; simp
      j_mul_j := by rw [sq (by decide)]; simp
      i_mul_j := rfl
      j_mul_i := by rw [sk (by decide) (by decide) (by decide)]; simp
    }
    exact ⟨b.liftHom⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Modes
