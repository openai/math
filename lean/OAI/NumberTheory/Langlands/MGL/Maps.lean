module

public import OAI.NumberTheory.Langlands.MGL.Split
import OAI.NumberTheory.Langlands.MGL.BasicMap

/-!
# Evaluation maps and determinant identities
-/

public section

open Filter

namespace OAI.NumberTheory.Langlands.MGL

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

section eval

variable (v : Place F)

lemma det_eval (g : MGL n (Adele F)) :
    det (eval v g) = det g v :=
  Matrix.GeneralLinearGroup.map_det (Adele.eval v).toRingHom _

lemma eval_scalar (x : Idele F) :
    eval v (scalar (Fin n) x) = scalar (Fin n) (x v) :=
  Matrix.GeneralLinearGroup.map_scalar _ _

lemma eval_diag (x : Fin n → Idele F) :
    eval v (diag x) = diag (fun i ↦ x i v) :=
  map_diag _ _

lemma eval_weyl (w : Equiv.Perm (Fin n)) :
    eval v (weyl (Adele F) w) = weyl v.Comp w :=
  map_weyl _ _

lemma eval_root {i j : Fin n} (h : i ≠ j) (x : Adele F) :
    eval v (root h x) = root h (x v) :=
  map_root _ _ _

lemma eval_rat (g : MGL n F) :
    eval v (rat g) = map (algebraMap F v.Comp) g := rfl

lemma single_scalar (x : v.Compˣ) :
    single v (scalar (Fin n) x) = scalar (Fin n) (Idele.single v x) := by
  refine ext_eval fun w ↦ ?_
  rcases eq_or_ne w v with rfl|h <;> simp [eval_scalar, *]

lemma single_diag (x : Fin n → v.Compˣ) :
    single v (diag x) = diag (fun i ↦ Idele.single v (x i)) := by
  refine ext_eval fun w ↦ ?_
  rcases eq_or_ne w v with rfl|h
  · simp [eval_diag]
  · rw [eval_single_of_ne h, eval_diag]
    simp_rw [Idele.single_of_ne h]
    exact (map_one diag).symm

lemma single_root {i j : Fin n} (h : i ≠ j) (x : v.Comp) :
    single v (root h x) = root h (Adele.single v x) := by
  refine ext_eval fun w ↦ ?_
  rcases eq_or_ne w v with rfl|hne
  · simp [eval_root]
  · rw [eval_single_of_ne hne, eval_root, Adele.single_of_ne hne, root_zero]

lemma det_single (g : MGL n v.Comp) :
    det (single v g) = Idele.single v (det g) := by
  refine (Idele.equiv F).injective (DFunLike.ext _ _ fun w ↦ ?_)
  rw [Idele.equiv_apply, Idele.equiv_apply, ← det_eval]
  rcases eq_or_ne w v with rfl|h <;> simp [*]

lemma detNorm_single (g : MGL n v.Comp) :
    detNorm (single v g) = detNorm g := by
  rw [detNorm_adele, det_single, Idele.modulus_single]; rfl

end eval

lemma det_rat (g : MGL n F) :
    det (rat g) = Idele.principal F (det g) :=
  Matrix.GeneralLinearGroup.map_det _ _

lemma eval_split_finite (v : FinPlace F) (t : Multiplicative ℝ) :
    eval v.toPlace (split n F t) = 1 := by
  change eval _ (scalar _ (Idele.split F _)) = _
  rw [eval_scalar, Idele.split_finite, map_one]

lemma eventually_detNorm_one (g : MGL n (Adele F)) :
    ∀ᶠ v : Place F in cofinite, detNorm (eval v g) = 1 :=
  (eventually_maxK g).mono fun _ ↦ detNorm_of_mem_maxK

lemma hasProd_detNorm (g : MGL n (Adele F)) :
    HasProd (fun v : Place F ↦ detNorm (eval v g)) (detNorm g) := by
  have e (v : Place F) :
      detNorm (eval v g) = (modulus v.Comp (det g v) : ℝ) := by
    rw [← det_eval]; rfl
  simp_rw [e]
  exact (Idele.hasProd_modulus_val (det g)).map NNReal.toRealHom NNReal.continuous_coe

lemma detNorm_eq_finprod (g : MGL n (Adele F)) :
    detNorm g = ∏ᶠ v : Place F, detNorm (eval v g) :=
  (hasProd_detNorm g).tprod_eq.symm.trans (tprod_eq_finprod (eventually_detNorm_one g))

lemma detNorm_of_mem_adelK {g : MGL n (Adele F)} (h : g ∈ adelK n F) :
    detNorm g = 1 := by
  rw [detNorm_eq_finprod]
  simp [fun v ↦ detNorm_of_mem_maxK (mem_adelK.mp h v)]

end OAI.NumberTheory.Langlands.MGL
