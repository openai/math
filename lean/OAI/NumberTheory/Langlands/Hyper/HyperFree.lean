module

public import Mathlib.Algebra.RingQuot
public import OAI.NumberTheory.Langlands.Hyper.DGA
public import Mathlib.LinearAlgebra.TensorAlgebra.Basic
import OAI.NumberTheory.Langlands.Hyper.Grade.Assemble

/-!
# Free signed extensions

We impose signed commutation on all pairs of monomials.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

variable {k : Type} [Field k]
  {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {V : Type*} [AddCommGroup V] [Module k V]
  (a : Signed k A) (g : Grade k V)

namespace Free

abbrev Raw (k : Type) [Field k] (A V : Type*) [Ring A] [Algebra k A]
    [AddCommGroup V] [Module k V] := TensorAlgebra k (A × V)

def left (k : Type) [Field k] (A V : Type*) [Ring A] [Algebra k A]
    [AddCommGroup V] [Module k V] : A →ₗ[k] Raw k A V :=
  TensorAlgebra.ι k ∘ₗ LinearMap.inl ..

def right (k : Type) [Field k] (A V : Type*) [Ring A] [Algebra k A]
    [AddCommGroup V] [Module k V] : V →ₗ[k] Raw k A V :=
  TensorAlgebra.ι k ∘ₗ LinearMap.inr ..

inductive Word : ℤ → Raw k A V → Prop
  | left {i x} (hx : a.Homog i x) : Word i (Free.left k A V x)
  | right {i x} (hx : g.Homog i x) : Word i (Free.right k A V x)
  | mul {i j x y} (hx : Word i x) (hy : Word j y) : Word (i+j) (x*y)

inductive Rel : Raw k A V → Raw k A V → Prop
  | one : Rel (left k A V 1) 1
  | mul (x y) : Rel (left k A V (x*y)) (left k A V x * left k A V y)

  | braid {i j x y} (hx : Word a g i x) (hy : Word a g j y) :
      Rel (x*y) (sgn k (i*j) • (y*x))

end Free

/-- The free signed extension of `a` by generators `g`. -/
def Free := RingQuot (Free.Rel a g)
deriving Ring, Algebra k

namespace Free

def q : Raw k A V →ₐ[k] Free a g := RingQuot.mkAlgHom k _

lemma q_rel {x y} (h : Rel a g x y) : q a g x = q a g y :=
  RingQuot.mkAlgHom_rel k h

def base : A →ₐ[k] Free a g :=
  AlgHom.ofLinearMap ((q a g).toLinearMap ∘ₗ left k A V)
    ((q_rel a g .one).trans (map_one _))
    (fun _ _ => (q_rel a g (.mul ..)).trans (map_mul _ _ _))

def gen : V →ₗ[k] Free a g := (q a g).toLinearMap ∘ₗ right k A V

lemma q_braid {i j x y} (hx : Word a g i x) (hy : Word a g j y) :
    q a g x * q a g y = sgn k (i*j) • (q a g y * q a g x) := by
  rw [← map_mul,q_rel _ _ (.braid hx hy),map_smul,map_mul]

@[elab_as_elim]
lemma induction {P : Free a g → Prop} (x)
    (base : ∀ x, P (base a g x)) (gen : ∀ x, P (gen a g x))
    (mul : ∀ x y, P x → P y → P (x*y))
    (add : ∀ x y, P x → P y → P (x+y)) : P x := by
  obtain ⟨x,rfl⟩ := (show Function.Surjective (q a g) from RingQuot.mkAlgHom_surjective k _) x
  induction x using TensorAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes,← (Free.base a g).commutes]
    exact base _
  | ι x =>
    rw [show x = (x.1,0)+(0,x.2) by simp,map_add,map_add]
    exact add _ _ (base _) (gen _)
  | mul _ _ hx hy => rw [map_mul]; exact mul _ _ hx hy
  | add _ _ hx hy => rw [map_add]; exact add _ _ hx hy

inductive Comb : Free a g → Prop
  | word {i x} (hx : Word a g i x) : Comb (q a g x)
  | add {x y} (hx : Comb x) (hy : Comb y) : Comb (x+y)

lemma comb (x) : Comb a g x := by
  induction x using induction a g with
  | base x =>
    induction x using a.induction with
    | homog _ _ hx => exact .word (.left hx)
    | add _ _ hx hy => rw [map_add]; exact hx.add hy
  | gen x =>
    induction x using g.induction with
    | homog _ _ hx => exact .word (.right hx)
    | add _ _ hx hy => rw [map_add]; exact hx.add hy
  | add _ _ hx hy => exact hx.add hy
  | mul _ _ hx hy =>
    induction hx with
    | add _ _ hx hy => rw [add_mul]; exact hx.add hy
    | word hx =>
      induction hy with
      | add _ _ hx hy => rw [mul_add]; exact hx.add hy
      | word hy => rw [← map_mul]; exact .word (.mul hx hy)

section Rec

variable (f : A →ₐ[k] B) (u : V →ₗ[k] B)

def subst : Raw k A V →ₐ[k] B := TensorAlgebra.lift k (f.toLinearMap.coprod u)

lemma subst_left (x) : subst f u (left k A V x) = f x := by simp [subst,left]

lemma subst_right (x) : subst f u (right k A V x) = u x := by simp [subst,right]

def Valid := ∀ ⦃i j x y⦄, Word a g i x → Word a g j y →
  subst f u x * subst f u y = sgn k (i*j) • (subst f u y * subst f u x)

variable {a g f u}

lemma subst_rel (h : Valid a g f u) : ∀ ⦃x y⦄, Rel a g x y → subst f u x = subst f u y := by
  intro x y r
  cases r with
  | one => rw [subst_left,map_one,map_one]
  | mul => rw [subst_left,map_mul,map_mul,subst_left,subst_left]
  | braid hx hy => rw [map_mul,map_smul,map_mul]; exact h hx hy

def eval (h : Valid a g f u) : Free a g →ₐ[k] B :=
  RingQuot.liftAlgHom k ⟨_,subst_rel h⟩

lemma eval_q (h : Valid a g f u) (x) : eval h (q a g x) = subst f u x :=
  RingQuot.liftAlgHom_mkAlgHom_apply ..

lemma eval_base (h : Valid a g f u) (x) : eval h (base a g x) = f x :=
  (eval_q h _).trans (subst_left ..)

lemma eval_gen (h : Valid a g f u) (x) : eval h (gen a g x) = u x :=
  (eval_q h _).trans (subst_right ..)

end Rec

section Spin

variable (t : kˣ)

def baseSpin := (base a g).comp (a.spin t)

def genSpin := gen a g ∘ₗ g.scale t

lemma subst_spin {i x} (hx : Word a g i x) :
    subst (baseSpin a g t) (genSpin a g t) x = (t:k)^i • q a g x := by
  induction hx with
  | left hx =>
    rw [subst_left]
    change base a g (a.scale t _) = _
    rw [hx,map_smul]; rfl
  | right hx =>
    rw [subst_right]
    change gen a g (g.scale t _) = _
    rw [hx,map_smul]; rfl
  | mul _ _ hx hy =>
    rw [map_mul,hx,hy,map_mul,smul_mul_assoc,mul_smul_comm,zpow_add₀ t.ne_zero,mul_smul]

lemma validSpin : Valid a g (baseSpin a g t) (genSpin a g t) := by
  intro i j x y hx hy
  rw [subst_spin _ _ _ hx,subst_spin _ _ _ hy,smul_mul_assoc,mul_smul_comm,
    smul_mul_assoc,mul_smul_comm,q_braid _ _ hx hy]
  simp only [← mul_smul]
  congr 1
  ac_rfl

def spin := eval (validSpin a g t)

end Spin

lemma weight_word {i x} (hx : Word a g i x) :
    Weight (fun t => (spin a g t).toLinearMap) i (q a g x) :=
  fun t => (eval_q _ x).trans (subst_spin _ _ t hx)

def gr : Grade k (Free a g) where
  scale t := (spin a g t).toLinearMap
  spanning _ hom add x := by
    induction comb a g x with
    | word hx => exact hom _ _ (weight_word _ _ hx)
    | add _ _ hx hy => exact add _ _ hx hy

lemma homog_word {i x} (hx : Word a g i x) : (gr a g).Homog i (q a g x) :=
  weight_word _ _ hx

variable [CharZero k]

lemma of_word {i} {P : Free a g → Prop} (word : ∀ x, Word a g i x → P (q a g x))
    (add : ∀ x y, P x → P y → P (x+y)) {x} (hx : (gr a g).Homog i x) : P x := by
  rw [← hx.proj_self]
  clear hx
  induction comb a g x with
  | word hx =>
    rw [(homog_word _ _ hx).proj_eq]
    split
    · next h => exact word _ (h.symm ▸ hx)
    · simpa using word _ (.left (a.homog_zero i))
  | add _ _ hx hy => rw [map_add]; exact add _ _ hx hy

def signed : Signed k (Free a g) where
  toGrade := gr a g
  homog_one t := by
    rw [zpow_zero,one_smul]
    exact map_one (spin a g t)
  mult t := map_mul (spin a g t)
  comm {i x} hx y := by
    induction comb a g y with
    | add _ _ hy hz => rw [mul_add,map_add,add_mul,hy,hz]
    | word hy =>
      rw [(homog_word _ _ hy).bend]
      revert hx
      refine of_word _ _ (P := fun x => x * _ = _ * x) ?_ ?_
      · intro x hx
        rw [smul_mul_assoc]
        exact q_braid _ _ hx hy
      · intro _ _ hx hy
        rw [add_mul,mul_add,hx,hy]

def incl : a.Hom (signed a g) where
  toAlgHom := base a g
  degree := Grade.degree_zero_iff.mpr fun _ _ => eval_base ..

lemma degree_gen : g.Degree (signed a g).toGrade 0 (gen a g) :=
  Grade.degree_zero_iff.mpr fun _ _ => eval_gen ..

lemma homog_induction {P : ℤ → Free a g → Prop}
    (base : ∀ i x, a.Homog i x → P i (base a g x))
    (gen : ∀ i x, g.Homog i x → P i (gen a g x))
    (add : ∀ i x y, (signed a g).Homog i x → (signed a g).Homog i y →
      P i x → P i y → P i (x+y))
    (mul : ∀ i j x y, (signed a g).Homog i x → (signed a g).Homog j y →
      P i x → P j y → P (i+j) (x*y))
    (i x) (hx : (signed a g).Homog i x) : P i x :=
  (of_word _ _ (P := fun x => (signed a g).Homog i x ∧ P i x) (by
    clear hx x
    intro x hx
    refine ⟨homog_word _ _ hx, ?_⟩
    induction hx with
    | left hx => exact base _ _ hx
    | right hx => exact gen _ _ hx
    | mul hx hy h k =>
      rw [map_mul]
      exact mul _ _ _ _ (homog_word _ _ hx) (homog_word _ _ hy) h k)
    (fun _ _ hx hy => ⟨hx.1.add hy.1,add _ _ _ hx.1 hy.1 hx.2 hy.2⟩) hx).2

section Lift

variable {a g} {b : Signed k B}
  (f : a.Hom b) (u : V →ₗ[k] B) (hu : g.Degree b.toGrade 0 u)

omit [CharZero k] in
include hu in
lemma valid : Valid a g f.toAlgHom u := by
  have hom i x (hx : Word a g i x) : b.Homog i (subst f.toAlgHom u x) := by
    induction hx with
    | left hx => rw [subst_left]; exact f.homog hx
    | right hx => rw [subst_right]; exact hu.pres hx
    | mul _ _ hx hy => rw [map_mul]; exact b.homog_mul hx hy
  exact fun _ _ _ _ hx hy => b.comm_sgn (hom _ _ hx) (hom _ _ hy)

/-- Universal property. -/
def lift : (signed a g).Hom b where
  toAlgHom := eval (valid f u hu)
  degree := by
    refine Grade.degree_of_homog ?_
    simp only [add_zero,AlgHom.toLinearMap_apply]
    apply homog_induction
    · intro _ _ hx
      rw [eval_base]
      exact f.homog hx
    · intro _ _ hx
      rw [eval_gen]
      exact hu.pres hx
    · intro _ _ _ _ _ hx hy
      rw [map_add]
      exact hx.add hy
    · intro _ _ _ _ _ _ hx hy
      rw [map_mul]
      exact b.homog_mul hx hy

@[simp] lemma lift_base (x) : lift f u hu (base a g x) = f x := eval_base (valid f u hu) _
@[simp] lemma lift_gen (x) : lift f u hu (gen a g x) = u x := eval_gen (valid f u hu) _

lemma ext {f f' : (signed a g).Hom b}
    (base : ∀ x, f (base a g x) = f' (base a g x))
    (gen : ∀ x, f (gen a g x) = f' (gen a g x)) : f = f' := by
  ext x
  induction x using induction a g with
  | base => exact base _
  | gen => exact gen _
  | mul _ _ hx hy => rw [map_mul,map_mul,hx,hy]
  | add _ _ hx hy => rw [map_add,map_add,hx,hy]

end Lift

@[simp] lemma incl_apply (x) : incl a g x = base a g x := rfl

def aug := lift (Signed.Hom.id a) (0 : V →ₗ[k] A) (g := g) Grade.degree_zero
@[simp] lemma aug_base (x) : aug a g (base a g x) = x := lift_base ..

end Free
end OAI.NumberTheory.Langlands.Hyper
