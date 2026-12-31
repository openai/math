module

public import OAI.RepresentationTheory.Langlands.SCusp.Opposition
public import OAI.NumberTheory.Langlands.Blocks.ParabolicDefs
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Finite opposition: specialization to GL

See `upper_sum_kernel` (revision loc:opposition, average written as
unnormalized sum, standard cut; the property kernel zero on lower
fixed vectors is invariant under simultaneous conjugation).
-/

public noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp.Opposition

open NumberTheory.Langlands

variable {k : Type} [Field k] {n : ℕ} (s : Blocks n Bool)

local notation "Mat" => Matrix (Fin n) (Fin n) k

def column (b : Bool) : Mat :=
  Matrix.diagonal fun i => if s.idx i = b then 1 else 0

lemma column_cut : Cut (column (k := k) s false) (column s true) := by
  constructor <;> simp only [column, Matrix.diagonal_mul_diagonal] <;>
    ext i j <;> by_cases h : i = j
  all_goals first | (subst j; cases he : s.idx i <;> simp [he]) | simp [h]

lemma inRect_column (a b : Bool) (x : Mat) :
    InRect (column s a) (column s b) x ↔
    ∀ i j, ¬(s.idx i = a ∧ s.idx j = b) → x i j = 0 := by
  constructor
  · intro h i j hne
    by_cases hi : s.idx i = a
    · rw [← h.r]
      have hj : ¬ s.idx j = b := fun hj => hne ⟨hi,hj⟩
      simp [column, hj]
    · rw [← h.l]; simp [column, hi]
  · intro h
    constructor
    · ext i j
      by_cases hi : s.idx i = a
      · simp [column, hi]
      · simp [column, hi, h i j (mt And.left hi)]
    · ext i j
      by_cases hj : s.idx j = b
      · simp [column, hj]
      · simp [column, hj, h i j (mt And.right hj)]

lemma upper (g : MGL n k) :
    g ∈ s.unipotent k ↔ InRect (column s false) (column s true) (g.val - 1) := by
  rw [s.mem_unipotent, inRect_column]
  simp only [Matrix.sub_apply, sub_eq_zero, ← Bool.lt_iff, not_lt]

lemma lower (g : MGL n k) :
    g ∈ s.lowerUnipotent k ↔ InRect (column s true) (column s false) (g.val - 1) := by
  rw [s.mem_lowerUnipotent_iff_transpose, upper, inRect_column, inRect_column]
  have he (i j) : ((MGL.transpose g).val - 1) i j = (g.val - 1) j i := by
    simp [Matrix.one_apply, eq_comm]
  simp only [he]
  exact ⟨fun h i j hne => h j i (mt And.symm hne), fun h i j hne => h j i (mt And.symm hne)⟩

lemma matrix_regular : Regular Mat := by
  intro x
  let f := Matrix.toLinAlgEquiv' x
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g',rfl⟩ := g.exists_extend
  refine ⟨Matrix.toLinAlgEquiv'.symm g', Matrix.toLinAlgEquiv'.injective ?_⟩
  rw [map_mul, map_mul, AlgEquiv.apply_symm_apply]
  exact LinearMap.ext fun v =>
    congrArg Subtype.val (LinearMap.congr_fun hg (f.rangeRestrict v))

variable [Finite k] {V : Type} [AddCommGroup V] [Module ℂ V]

theorem upper_sum_kernel (π : MGL n k →* Module.End ℂ V)
    [Fintype (s.unipotent k)] (v : V)
    (hv : ∀ g ∈ s.lowerUnipotent k, π g v = v)
    (hz : ∑ g : s.unipotent k, π g.val v = 0) : v = 0 := by
  have cut := column_cut (k := k) s
  let A := avg π (column s false) (column s true)
  apply inject (π := π) matrix_regular cut
  · intro x hx
    apply hv _ ((lower _ _).mpr _)
    rw [trans_val (hx.sq cut.swap), add_sub_cancel_left]
    exact hx
  · have he (g : s.unipotent k) : A (π g.val v) = A v := by
      have h := (upper s _).mp g.prop
      have ht : trans (g.val.val - 1) = g.val :=
        Units.ext (by rw [trans_val (h.sq cut), add_sub_cancel])
      rw [← ht]
      exact cut.avg_act π h _
    apply_fun A at hz
    simp only [map_sum, he, Finset.sum_const, Finset.card_univ, map_zero] at hz
    rw [← Nat.cast_smul_eq_nsmul ℂ] at hz
    exact (smul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

end OAI.RepresentationTheory.Langlands.SCusp.Opposition
