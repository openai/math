import OAI.RepresentationTheory.CurrentAlgebra.LogarithmicDerivative

/-!
Primitives and evaluation criteria for normalized homogeneous cocycles.
-/

/-! Vanishing of weight≥2 second regular group cohomology for the free system. -/

namespace OAI.RepresentationTheory.CurrentAlgebra

noncomputable section

open scoped Classical TensorProduct
open Module

open Algebraic Algebraic.GL2

open OAI.Algebra.BigradedComplex Graded

structure HomogeneousCocycle (n : ℕ) where
  η : FreeGroupOnNonzeroMatrices → FreeGroupOnNonzeroMatrices → ℂ
  one_eta (y : FreeGroupOnNonzeroMatrices) : η 1 y = 0
  eta_one (x : FreeGroupOnNonzeroMatrices) : η x 1 = 0
  cocycle (x y z : FreeGroupOnNonzeroMatrices) :
    η x y + η (x*y) z = η y z + η x (y*z)
  poly : IsPolynomial (free.O.prod free.O) (fun p => η p.1 p.2)
  scale (t : ℂ) (x y : FreeGroupOnNonzeroMatrices) :
    η (dilation t x) (dilation t y) = t ^ n * η x y

namespace HomogeneousCocycle
variable {n : ℕ} (d : HomogeneousCocycle n)

structure Extension (_d : HomogeneousCocycle n) where
  x : FreeGroupOnNonzeroMatrices
  c : ℂ

instance : Group d.Extension where
  mul a b := ⟨a.x * b.x, a.c + b.c + d.η a.x b.x⟩
  one := ⟨1, 0⟩
  inv a := ⟨a.x⁻¹, -a.c - d.η (a.x⁻¹) a.x⟩
  mul_assoc := by
    rintro ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩
    change Extension.mk ((x*y)*z) (a+b+d.η x y + c + d.η (x*y) z) =
      Extension.mk (x*(y*z)) (a+(b+c+d.η y z) + d.η x (y*z))
    refine congrArg₂ _ (mul_assoc x y z) ?_
    linear_combination d.cocycle x y z
  one_mul := by
    rintro ⟨x, a⟩
    change Extension.mk (1*x) (0+a+d.η 1 x) = _
    simp [one_eta]
  mul_one := by
    rintro ⟨x, a⟩
    change Extension.mk (x*1) (a+0+d.η x 1) = _
    simp [eta_one]
  inv_mul_cancel := by
    rintro ⟨x, a⟩
    exact congrArg₂ Extension.mk (inv_mul_cancel x) (show
      -a-d.η x⁻¹ x + a + d.η x⁻¹ x = 0 by ring)

private def letter (v : TracelessMatrix) : d.Extension :=
  ⟨γ v, (2^n - 2)⁻¹ * d.η (γ v) (γ v)⟩

private theorem letter_zero : d.letter 0 = 1 := by
  rw [letter, γ_zero, d.one_eta, mul_zero]
  rfl

def primitive (x : FreeGroupOnNonzeroMatrices) : ℂ := (γLift d.letter x).c

private theorem lift_x (x : FreeGroupOnNonzeroMatrices) : (γLift d.letter x).x = x := by
  let p : d.Extension →* FreeGroupOnNonzeroMatrices := ⟨⟨Extension.x, rfl⟩, fun _ _ => rfl⟩
  refine γ_ext (p.comp (γLift d.letter)) (.id _) (fun v => ?_) x
  rw [MonoidHom.comp_apply, γLift_apply d.letter_zero]; rfl

theorem primitive_one : d.primitive 1 = 0 := by rw [primitive, map_one]; rfl

theorem primitive_mul (x y : FreeGroupOnNonzeroMatrices) :
    d.primitive (x*y) = d.primitive x + d.primitive y + d.η x y := by
  rw [primitive, map_mul]
  change _ + d.η (γLift d.letter x).x (γLift d.letter y).x = _
  rw [d.lift_x, d.lift_x]; rfl

theorem primitive_inv (x : FreeGroupOnNonzeroMatrices) :
    d.primitive x⁻¹ = -d.primitive x - d.η x⁻¹ x := by
  have := d.primitive_mul x⁻¹ x
  rw [inv_mul_cancel, HomogeneousCocycle.primitive_one] at this
  linear_combination -this

theorem primitive_letter (v : TracelessMatrix) :
    d.primitive (γ v) = (2^n - 2)⁻¹ * d.η (γ v) (γ v) := by
  rw [primitive, γLift_apply d.letter_zero]; rfl

theorem primitive_dilation (t : ℂ) (x : FreeGroupOnNonzeroMatrices) :
    d.primitive (dilation t x) = t^n * d.primitive x := by
  induction x using letter_induction with
  | letter v =>
    rw [dilation_γ, primitive_letter, primitive_letter, ← dilation_γ, HomogeneousCocycle.scale]
    ring
  | mul => rw [map_mul, primitive_mul, primitive_mul, HomogeneousCocycle.scale]; simp [*,mul_add]
  | inv => rw [map_inv, primitive_inv, primitive_inv, ← map_inv, HomogeneousCocycle.scale]; simp [*,mul_sub]

theorem primitive_double (hn : n ≠ 1) (v : TracelessMatrix) :
    d.primitive (γ ((2 : ℂ) • v)) = d.primitive (γ v * γ v) := by
  rw [← dilation_γ, primitive_dilation, primitive_mul, primitive_letter]
  linear_combination d.η (γ v) (γ v) * mul_inv_cancel₀ (double_ne hn)

private def centralExtensionCoords : CoordinateRing FreeGroupOnNonzeroMatrices :=
  Algebra.adjoin ℂ (insert d.primitive (free.O : Set (FreeGroupOnNonzeroMatrices → ℂ)))

private theorem mem_centralExtensionCoords : d.primitive ∈ d.centralExtensionCoords :=
  Algebra.subset_adjoin (Set.mem_insert ..)

private theorem inside : IsRegular d.centralExtensionCoords free.O (fun x => x) :=
  fun _ h => Algebra.subset_adjoin (Set.mem_insert_of_mem _ h)

private theorem reg {X : Type} {A : CoordinateRing X} {p : X → FreeGroupOnNonzeroMatrices}
    (h : IsRegular A free.O p)
    (hp : IsPolynomial A (fun x => d.primitive (p x))) : IsRegular A d.centralExtensionCoords p :=
  IsRegular.adjoin (by rintro _ (rfl|hf); exact hp.coord; exact h hf)

private theorem poly_primitive : IsPolynomial d.centralExtensionCoords d.primitive :=
  IsPolynomial.scalar.mpr d.mem_centralExtensionCoords

private theorem regular : RegularGroup d.centralExtensionCoords where
  reg_mul := by
    have r := (d.inside.comp IsRegular.fst).pair (d.inside.comp IsRegular.snd)
    refine d.reg (free.regular.reg_mul.comp r) ?_
    exact (((d.poly_primitive.comp IsRegular.fst).add (d.poly_primitive.comp IsRegular.snd)).add
      (d.poly.comp r)).congr (fun _ => (d.primitive_mul ..).symm)
  reg_inv := by
    have r := free.regular.reg_inv.comp d.inside
    exact d.reg r <|
      (d.poly_primitive.neg.sub (d.poly.comp (r.pair d.inside))).congr
        (fun _ => (d.primitive_inv _).symm)

private theorem admissibleCoordinates (hn : n ≠ 1) :
    AdmissibleCoordinates d.centralExtensionCoords where
  regular := d.regular
  reg_dilation := d.reg (free.reg_dilate.comp (IsRegular.fst.pair (d.inside.comp IsRegular.snd))) <|
    (((line_var.pow n).comp IsRegular.fst).mul (d.poly_primitive.comp IsRegular.snd)).congr
      (fun _ => (d.primitive_dilation ..).symm)
  reg_γ := d.reg admissibleCoordinates_free.reg_γ <|
    ((IsPolynomial.const ((2^n - 2 : ℂ)⁻¹)).mul
      (d.poly.comp (admissibleCoordinates_free.reg_γ.pair admissibleCoordinates_free.reg_γ))).congr
        (fun _ => (d.primitive_letter _).symm)
  dyadic hf v := by
    suffices d.centralExtensionCoords ≤ doubling v from this hf
    apply Algebra.adjoin_le
    rintro _ (rfl|hg)
    · exact d.primitive_double hn v
    · exact admissibleCoordinates_free.dyadic hg v

theorem mem_free (hn : n ≠ 1) : d.primitive ∈ free.O :=
  (d.admissibleCoordinates hn).le_free d.mem_centralExtensionCoords

theorem exact_eta (hn : n ≠ 1) : ∃ f ∈ weightSpace free n, ev 1 f = 0 ∧
    ∀ x y, ev (x*y) f = ev x f + ev y f + d.η x y :=
  ⟨⟨d.primitive, d.mem_free hn⟩, (mem_weight ..).mpr (fun _ _ => d.primitive_dilation ..),
    d.primitive_one, d.primitive_mul⟩

end HomogeneousCocycle

end

end OAI.RepresentationTheory.CurrentAlgebra

namespace OAI.RepresentationTheory.CurrentAlgebra

noncomputable section

open scoped Classical TensorProduct
open Module

open Algebraic Algebraic.GL2

open OAI.Algebra.BigradedComplex Graded

variable {N : Type} [Group N] (R : DilationGroup N)

private abbrev ListFunctional (N : Type) := List N → ℂ

private def headOp (f : R.O) : End ℂ (ListFunctional N) where
  toFun g := fun
    | [] => 0
    | x :: l => ev x (removeConstant R.O f) * g l
  map_add' _ _ := by ext (_|_); exact (add_zero _).symm; exact mul_add ..
  map_smul' c g := by
    ext (_|_)
    · exact (mul_zero c).symm
    · exact mul_left_comm ..

private def asHead : R.O →ₗ[ℂ] End ℂ (ListFunctional N) where
  toFun := headOp R
  map_add' f g := LinearMap.ext fun _ => funext fun
    | [] => (add_zero _).symm
    | x :: _ => by simp [headOp, add_mul]
  map_smul' c f := LinearMap.ext fun _ => funext fun
    | [] => (mul_zero c).symm
    | x :: _ => by simp [headOp,mul_assoc]

private theorem tangentCondition_head : R.Normalized False (asHead R) where
  one := LinearMap.ext fun _ => funext fun
    | [] => rfl
    | _ :: _ => by simp [asHead, headOp, ev_removeConstant]
  mul h := h.elim

private def tensorFormAction : R.Form False →ₐ[ℂ] End ℂ (ListFunctional N) :=
  R.formLift False (asHead R) (tangentCondition_head R) False.elim

private def emptyIndicator : ListFunctional N
  | [] => 1
  | _ :: _ => 0

/-- Evaluate Ω tensors. -/
def evalTensorForm (l : List N) : R.Form False →ₗ[ℂ] ℂ where
  toFun a := tensorFormAction R a emptyIndicator l
  map_add' a b := by rw [map_add]; rfl
  map_smul' c a := by rw [map_smul]; rfl

variable {R}

theorem evalTensorForm_one : evalTensorForm R [] 1 = 1 := by
  change tensorFormAction R 1 emptyIndicator [] = _
  rw [map_one]; rfl

theorem evalTensorForm_cons (x : N) (l : List N) (f : R.O) (a : R.Form False) :
    evalTensorForm R (x :: l) (R.tau False f * a) =
      ev x (removeConstant R.O f) * evalTensorForm R l a := by
  change tensorFormAction R _ emptyIndicator _ = _
  rw [tensorFormAction, map_mul, DilationGroup.formLift_tau]; rfl

theorem evalTensorForm_tau (x : N) (f : R.O) :
    evalTensorForm R [x] (R.tau False f) = ev x (removeConstant R.O f) := by
  rw [← mul_one (R.tau False _), evalTensorForm_cons, evalTensorForm_one, mul_one]

theorem evalTensorForm_pair (x y : N) (f g : R.O) :
    evalTensorForm R [x, y] (R.tau False f * R.tau False g) =
      ev x (removeConstant R.O f) * ev y (removeConstant R.O g) := by
  rw [evalTensorForm_cons, evalTensorForm_tau]

theorem evalTensorForm_tensor (x y : N) (l : List N)
    (t : R.O ⊗[ℂ] R.O) (a : R.Form False) :
    evalTensorForm R (x :: y :: l) (tauSq R False t * a) =
      ev y (evalTensor x (TensorProduct.map (removeConstant _) (removeConstant _) t)) *
        evalTensorForm R l a := by
  induction t with
  | tmul => simp [tauSq_tmul,mul_assoc,evalTensorForm_cons]
  | add => simp [add_mul, *]

theorem evalTensorForm_tauSq (x y : N) (t : R.O ⊗[ℂ] R.O) :
    evalTensorForm R [x, y] (tauSq R False t) =
      ev y (evalTensor x (TensorProduct.map (removeConstant _) (removeConstant _) t)) := by
  rw [← mul_one (tauSq R False _), evalTensorForm_tensor, evalTensorForm_one, mul_one]

theorem evalTensorForm_dt (x y : N) (l : List N)
    (f : R.O) (a : R.Form False) :
    evalTensorForm R (x :: y :: l) ((R.form False).d (R.tau False f) * a) =
      (ev (y*x) f - ev x f - ev y f + ev 1 f) * evalTensorForm R l a := by
  rw [differential, reducedCoproduct, LinearMap.comp_apply, tauSq_removeConstant,
      evalTensorForm_tensor]
  exact congrArg (· * evalTensorForm R l a) (ev_reducedCoproduct R f x y)

theorem evalTensorForm_d_tau (x y : N) (f : R.O) :
    evalTensorForm R [x, y] ((R.form False).d (R.tau False f)) =
      ev (y*x) f - ev x f - ev y f + ev 1 f := by
  rw [← mul_one ((R.form False).d _), evalTensorForm_dt, evalTensorForm_one, mul_one]

variable {m : ℕ}

theorem evalTensorForm_boundary (h : R.Positive) {a : R.Form False} (ha : a ∈ Component R False 2 m)
    (x y z : N) :
    evalTensorForm R [x, y, z] ((R.form False).d a) =
      evalTensorForm R [y*x, z] a - evalTensorForm R [y, z] a - evalTensorForm R [x, z*y] a +
        evalTensorForm R [x, y] a := by
  revert x y z
  refine component_two h ha (P := fun b => ∀ x y z, evalTensorForm R [x, y, z]
      ((R.form False).d b) =
      evalTensorForm R [y*x, z] b - evalTensorForm R [y, z] b - evalTensorForm R [x, z*y] b + evalTensorForm R [x, y] b)
    (by simp) ?_ ?_
  · intro _ _ h₁ h₂ x y z
    simp only [map_add, h₁, h₂]
    ring
  · intro _ _ _ _ _ f _ g _ x y z
    rw [leibniz_tau, map_sub, evalTensorForm_dt, evalTensorForm_cons, evalTensorForm_tau,
        evalTensorForm_d_tau]
    simp only [evalTensorForm_pair, ev_removeConstant]
    ring

private theorem pair_image (h : R.Positive) {a : R.Form False} (ha : a ∈ Component R False 2 m) :
    a ∈ LinearMap.range (tauSq R False) :=
  component_two h ha (P := fun b => b ∈ LinearMap.range (tauSq R False))
    (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
    (fun _ _ _ _ _ f _ g _ => ⟨_, tauSq_tmul False f g⟩)

theorem evalTensorForm_ext (h : R.Positive) {a b : R.Form False} (ha : a ∈ Component R False 2 m)
    (hb : b ∈ Component R False 2 m)
    (eq : ∀ x y, evalTensorForm R [x, y] a = evalTensorForm R [x, y] b) : a = b := by
  obtain ⟨s, rfl⟩ := pair_image h ha
  obtain ⟨t, rfl⟩ := pair_image h hb
  rw [← tauSq_removeConstant False s, ← tauSq_removeConstant False t]
  refine congrArg (tauSq R False) (evalTensor_ext fun x => ev_ext fun y => ?_)
  rw [← evalTensorForm_tauSq, ← evalTensorForm_tauSq, eq]

/-- `IsPolynomial`-normalized-weight condition. -/
private structure NormalizedWeight (m : ℕ) (a : R.Form False) : Prop where
  left (z : N) : evalTensorForm R [1, z] a = 0
  right (z : N) : evalTensorForm R [z, 1] a = 0
  poly : IsPolynomial (R.O.prod R.O) (fun p => evalTensorForm R [p.2, p.1] a)
  dilation (t : ℂ) (y x : N) : evalTensorForm R [R.dilate t x, R.dilate t y] a =
    t^m * evalTensorForm R [x, y] a

private theorem weight_scale (h : R.Positive) (m : ℕ) (hm : 0 < m)
    {f : R.O} (hf : f ∈ weightSpace R m) (t : ℂ) (x : N) :
    ev (R.dilate t x) f = t^m * ev x f := by
  by_cases e : t = 0
  · rw [e, h x, unit_weight R hm.ne' hf, zero_pow hm.ne', zero_mul]
  exact (mem_weight ..).mp hf (Units.mk0 t e) x

private theorem normalizedWeight (h : R.Positive) {a : R.Form False}
    (ha : a ∈ Component R False 2 m) :
    NormalizedWeight m a := by
  refine component_two h ha (P := NormalizedWeight m) ?_ ?_ ?_
  · exact ⟨fun _ => map_zero _,fun _ => map_zero _,by simp only [map_zero]; exact IsPolynomial.const _,
      by simp⟩
  · intro a b ha hb
    refine ⟨by simp [ha.left, hb.left], by simp [ha.right, hb.right], ?_, ?_⟩
    · simp only [map_add]
      exact ha.poly.add hb.poly
    · simp [ha.dilation, hb.dilation, mul_add]
  · intro i j hi hj he f hf g hg
    refine ⟨by simp [evalTensorForm_pair, ev_removeConstant], by simp [evalTensorForm_pair, ev_removeConstant], ?_, ?_⟩
    · simp only [evalTensorForm_pair]
      exact ((poly_ev _).comp IsRegular.snd).mul ((poly_ev _).comp IsRegular.fst)
    · intro t y x
      rw [evalTensorForm_pair, evalTensorForm_pair, removeConstant_self (unit_weight R hi.ne' hf),
          removeConstant_self (unit_weight R hj.ne' hg),
        weight_scale h i hi hf, weight_scale h j hj hg, ← he, pow_add]
      ring

theorem omega_exact {a : free.Form False} (ha : a ∈ Component free False 2 m)
    (da : (free.form False).d a = 0) :
    ∃ f ∈ weightSpace free m, (free.form False).d (free.tau False f) = a := by
  by_cases z : a = 0
  · exact ⟨0, Submodule.zero_mem _, by simp [z]⟩
  have hm := (component_support free_positive ha z).1
  have h := normalizedWeight free_positive ha
  let d : HomogeneousCocycle m :=
    { η := fun y x => evalTensorForm free [x, y] a
      one_eta := h.right
      eta_one := h.left
      poly := h.poly
      scale := h.dilation
      cocycle := fun x y z => by
        have := evalTensorForm_boundary free_positive ha z y x
        rw [da, map_zero] at this
        linear_combination this }
  obtain ⟨f, hf, e, q⟩ := d.exact_eta (by omega)
  refine ⟨f, hf, evalTensorForm_ext free_positive (component_d (component_tau False hf)) ha
      (fun x y => ?_)⟩
  rw [evalTensorForm_d_tau, e, q]; change _ = d.η y x; ring

variable {O : CoordinateRing FreeGroupOnNonzeroMatrices}

theorem omega_injective (c : AdmissibleCoordinates O)
    (hm : 1 < m) {f : O} (hf : f ∈ weightSpace c.dilationGroup m)
    (df : (c.dilationGroup.form False).d (c.dilationGroup.tau False f) = 0) : f = 0 := by
  refine c.primitive_unique (by omega) hf fun x y => ?_
  have := evalTensorForm_d_tau y x f (R := c.dilationGroup)
  rw [df, map_zero, unit_weight c.dilationGroup (by omega) hf] at this
  linear_combination -this

theorem omega_tau_inj {f g : R.O} (hf : ev 1 f = 0) (hg : ev 1 g = 0)
    (h : R.tau False f = R.tau False g) : f = g := by
  refine ev_ext fun x => ?_
  have := congrArg (evalTensorForm R [x]) h
  rwa [evalTensorForm_tau, evalTensorForm_tau, removeConstant_self hf,
      removeConstant_self hg] at this

theorem omega_pull_inj {N' : Type} [Group N'] {R' : DilationGroup N'} {p : N →* N'}
    (h : R.DilationMap R' p) (hi : Function.Injective h.reg.pull) :
    Function.Injective (h.formMap (id : False → False)) := by
  obtain ⟨r, hr⟩ := retract_inj h.reg.pull.toLinearMap hi
  have left (f : R'.O) : r (h.reg.pull f) = f := hr f
  have n : R.Normalized False (R'.tau False ∘ₗ r) :=
    ⟨by rw [← map_one h.reg.pull, LinearMap.comp_apply, left, DilationGroup.tau_one], False.elim⟩
  obtain ⟨g, hg⟩ := R.form_lift False _ n False.elim
  have comp : g.comp (h.formMap (id : False → False)) = .id ℂ _ :=
    (R'.tau_gen False).ext (by simp [hg, left])
  have inv (x) : g (h.formMap (id : False → False) x) = x :=
    congrArg (fun u : R'.Form False →ₐ[ℂ] R'.Form False => u x) comp
  exact Function.LeftInverse.injective inv

end

end OAI.RepresentationTheory.CurrentAlgebra
