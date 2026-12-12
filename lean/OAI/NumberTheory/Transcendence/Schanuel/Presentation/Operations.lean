module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Tensor Matrix Classical
open scoped Kronecker

variable {I X Y Z : Type}

/-- A coordinate splitting that isolates the image of M in a right block. -/
structure Split [Fintype X] [Fintype Y] (M : Matrix Y X ℂ) where
  J : Type
  [fintype : Fintype J]
  mat : Matrix (J ⊕ X) Y ℂ
  surj : Surj mat
  inj : Inj mat
  pad (x) : mat *ᵥ M *ᵥ x = PP.pad J x

attribute [instance] Split.fintype

section
variable [Fintype X] [Fintype Y]

variable {M : Matrix Y X ℂ}

lemma Surj.card_le (h : Surj M) : Fintype.card Y ≤ Fintype.card X := by
  simpa using LinearMap.finrank_le_finrank_of_surjective (f := M.mulVecLin) h

lemma Inj.card_le (h : Inj M) : Fintype.card X ≤ Fintype.card Y := by
  simpa using LinearMap.finrank_le_finrank_of_injective (f := M.mulVecLin) h

lemma Inj.exists_split (h : Inj M) : Nonempty (Split M) := by
  let e := LinearEquiv.ofInjective M.mulVecLin h
  obtain ⟨q,hq⟩ := M.mulVecLin.range.exists_isCompl
  let f := (Module.finBasis ℂ q).equivFun.symm
  let J := Fin (Module.finrank ℂ q)
  let g := LinearEquiv.sumArrowLequivProdArrow J X ℂ ℂ ≪≫ₗ f.prodCongr e ≪≫ₗ
    q.prodEquivOfIsCompl _ hq.symm
  refine ⟨⟨J, LinearMap.toMatrix' g.symm.toLinearMap, ?_, ?_, ?_⟩⟩
  · intro x
    exact ⟨g x, by rw [LinearMap.toMatrix'_mulVec]; exact g.symm_apply_apply x⟩
  · intro x y hxy
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec] at hxy
    exact g.symm.injective hxy
  · intro x
    rw [LinearMap.toMatrix'_mulVec]
    apply g.injective
    change g (g.symm _) = (f 0).val + M *ᵥ x
    rw [g.apply_symm_apply, map_zero, Submodule.coe_zero, zero_add]

def Inj.split (h : Inj M) : Split M := Classical.choice h.exists_split

end

lemma Surj.codiag [Fintype X] [Fintype Y] [DecidableEq Y] (M : Matrix Y X ℂ) :
    Surj (fromCols M (1 : Matrix Y Y ℂ)) := fun y =>
  ⟨PP.pad X y, by rw [PP.pad, fromCols_mulVec_sumElim, mulVec_zero, one_mulVec, zero_add]⟩

lemma Inj.graph [Fintype X] [DecidableEq X] (M : Matrix Y X ℂ) :
    Inj (fromRows (1 : Matrix X X ℂ) M) := by
  intro x y h
  rw [fromRows_mulVec, fromRows_mulVec, one_mulVec, one_mulVec] at h
  exact funext fun i => congrFun h (.inl i)

namespace PP

/-- Condition the left block of the output. -/
@[implicit_reducible]
def fiber (p : PP (X ⊕ Y)) [Fintype X] : PP Y where
  K := p.K ⊕ X
  gen := p.gen.rows _ (Equiv.sumAssoc ..).injective

variable [Fintype X] [Fintype Y]

/-- Pull back a PP along an injective matrix, using a noncanonical splitting. -/
@[implicit_reducible]
def pull (q : PP Y) (M : Matrix Y X ℂ) (h : Inj M) : PP X :=
  (q.push h.split.mat h.split.surj).fiber

/-- Adjoin a linear image. -/
@[implicit_reducible]
def merge [DecidableEq Y] (p : PP X) (q : PP Y) (M : Matrix Y X ℂ) : PP Y :=
  (p.sum q).push _ (Surj.codiag M)

/-- Require membership after applying M. -/
@[implicit_reducible]
def guardAlong [DecidableEq X] (p : PP X) (q : PP Y) (M : Matrix Y X ℂ) : PP X :=
  (p.sum q).pull _ (Inj.graph M)

/-- Dimension overhead in a presentation. -/
def size (p : PP X) : ℝ := Fintype.card (p.K ⊕ X)

lemma size_eq (p : PP X) : p.size = Fintype.card p.K + (Fintype.card X : ℝ) := by
  simp [size]
lemma size_nonneg (p : PP X) : 0 ≤ p.size := Nat.cast_nonneg _
lemma dim_le_size (p : PP X) : (Fintype.card X : ℝ) ≤ p.size := by
  rw [size_eq]
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

@[simp] lemma size_pp (g : Gen X) : g.pp.size = Fintype.card X := by
  simp [Gen.pp, size_eq]

@[simp] lemma size_reindex (p : PP X) (e : X ≃ Y) : (p.reindex e).size = p.size := by
  simp [size_eq, reindex, Fintype.card_congr e]

lemma size_push_le (p : PP X) (M : Matrix Y X ℂ) (h : Surj M) :
    (p.push M h).size ≤ p.size := by
  rw [size_eq, size_eq]
  exact add_le_add le_rfl (Nat.cast_le.mpr h.card_le)

@[simp] lemma size_fiber (p : PP (X ⊕ Y)) : p.fiber.size = p.size := by
  simp [fiber, size_eq, add_assoc]

@[simp] lemma size_pull (q : PP Y) (M : Matrix Y X ℂ) (h : Inj M) :
    (q.pull M h).size = q.size := by
  rw [pull, size_fiber, size_eq, size_eq,
    le_antisymm h.split.surj.card_le h.split.inj.card_le]
  rfl

@[simp] lemma size_prod (p : PP X) (q : PP Y) :
    (p.prod q).size = p.size * q.size := by
  simp [size_eq, prod, add_mul, mul_add, add_assoc]
  exact add_left_comm ..

@[simp] lemma size_sigma [Fintype I] [Nonempty I] {A : I → Type} [∀ i, Fintype (A i)]
    (ps : ∀ i, PP (A i)) :
    (sigma ps).size = ∑ i, (ps i).size := by
  simp [size_eq, sigma, Fintype.card_sigma, Finset.sum_add_distrib]

@[simp] lemma size_sum (p : PP X) (q : PP Y) :
    (p.sum q).size = p.size + q.size := by
  simp [size_eq, sum, sigma, reindex, Fintype.card_sigma, sides]
  abel

omit [Fintype X] [Fintype Y] in
lemma rad_sum_le (p : PP X) (q : PP Y) :
    (p.sum q).portLayout.rad ≤ max p.portLayout.rad q.portLayout.rad := by
  apply PortLayout.rad_sigma_le (fun b => (sides p q b).portLayout)
  rintro (_|_)
  · exact le_max_left ..
  · exact le_max_right ..

omit [Fintype Y] in
lemma sol_push (p : PP X) (M : Matrix Y X ℂ) (h : Surj M)
    (v : p.portLayout.port → ℂ) (y : Y → ℂ) :
    (p.push M h).Sol v y ↔ ∃ x, p.Sol v x ∧ M *ᵥ x = y := by
  unfold Sol push Gen.push
  dsimp
  rw [← mulVec_mulVec, fromBlocks_mulVec, one_mulVec, zero_mulVec, zero_mulVec,
    add_zero, zero_add]
  constructor
  · intro h
    refine ⟨(p.gen.mat *ᵥ v) ∘ Sum.inr, ?_, funext fun i => congrFun h (.inr i)⟩
    ext (i|i)
    · exact congrFun h (.inl i)
    · rfl
  · rintro ⟨x,h,rfl⟩
    rw [h]
    rfl

omit [Fintype Y] in
lemma sol_fiber (p : PP (X ⊕ Y)) (v : p.portLayout.port → ℂ) (y : Y → ℂ) :
    p.fiber.Sol v y ↔ p.Sol v (pad X y) := by
  constructor
  · intro h
    ext (k|x)
    · exact congrFun h (.inl (.inl k))
    · cases x with
      | inl x => exact congrFun h (.inl (.inr x))
      | inr x => exact congrFun h (.inr x)
  · intro h
    ext ((k|x)|i)
    · exact congrFun h (.inl k)
    · exact congrFun h (.inr (.inl x))
    · exact congrFun h (.inr (.inr i))

lemma sol_pull (q : PP Y) (M : Matrix Y X ℂ) (h : Inj M)
    (v : q.portLayout.port → ℂ) (x : X → ℂ) :
    (q.pull M h).Sol v x ↔ q.Sol v (M *ᵥ x) := by
  unfold pull; rw [sol_fiber, sol_push]
  constructor
  · rintro ⟨y,hy,e⟩
    rwa [← h.split.inj (e.trans (h.split.pad x).symm)]
  · intro hx
    exact ⟨_,hx,h.split.pad x⟩

omit [Fintype X] [Fintype Y] in
lemma sol_reindex (p : PP X) (e : X ≃ Y)
    (v : p.portLayout.port → ℂ) (y : Y → ℂ) :
    (p.reindex e).Sol v y ↔ p.Sol v (y ∘ e) := by
  constructor
  · intro h
    ext (k|i)
    · exact congrFun h (.inl k)
    · have H := congrFun h (.inr (e i))
      change (p.gen.mat *ᵥ v) (.inr (e.symm (e i))) = y (e i) at H
      rwa [e.symm_apply_apply] at H
  · intro h
    ext (k|i)
    · exact congrFun h (.inl k)
    · exact (congrFun h (.inr (e.symm i))).trans (congrArg y (e.apply_symm_apply i))

lemma sol_sigma [Fintype I] [Nonempty I] {A : I → Type} (ps : ∀ i, PP (A i))
    (v : (sigma ps).portLayout.port → ℂ) (x : Sigma A → ℂ) :
    (sigma ps).Sol v x ↔ ∀ i,
      (ps i).Sol (v ∘ PortLayout.tag (fun i => (ps i).portLayout) i) (fun a => x ⟨i,a⟩) := by
  have H := Gen.sigmaMat_mulVec (fun i => (ps i).gen) v
  constructor
  · intro h i
    ext (k|a)
    · exact (H i (.inl k)).symm.trans (congrFun h (.inl ⟨i,k⟩))
    · exact (H i (.inr a)).symm.trans (congrFun h (.inr ⟨i,a⟩))
  · intro h
    ext (⟨i,k⟩|⟨i,a⟩)
    · exact (H i (.inl k)).trans (congrFun (h i) (.inl k))
    · exact (H i (.inr a)).trans (congrFun (h i) (.inr a))

omit [Fintype X] [Fintype Y] in
lemma sol_sum (p : PP X) (q : PP Y)
    (v : (p.sum q).portLayout.port → ℂ) (x : X ⊕ Y → ℂ) :
    (p.sum q).Sol v x ↔
      p.Sol (v ∘ PortLayout.tag (fun b => (sides p q b).portLayout) false) (x ∘ Sum.inl) ∧
      q.Sol (v ∘ PortLayout.tag (fun b => (sides p q b).portLayout) true) (x ∘ Sum.inr) := by
  unfold sum; rw [sol_reindex, sol_sigma, Bool.forall_bool]
  rfl

omit [Fintype X] in
lemma sol_pp (g : Gen X) (v : g.portLayout.port → ℂ) (x : X → ℂ) :
    g.pp.Sol v x ↔ g.mat *ᵥ v = x := by
  constructor
  · intro h
    exact funext fun i => congrFun h (.inr i)
  · intro h
    ext (_|i)
    · contradiction
    · exact congrFun h i
