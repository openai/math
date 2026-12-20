module
public import OAI.NumberTheory.RankCircuits.EC.Quadratic
public import Mathlib.Algebra.Category.Grp.Injective

/-!
# Euclidean realization of a lattice with quadratic Northcott height
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

variable {r : ℕ} {G H : Type*} [AddCommGroup G] [AddCommGroup H]

abbrev Steps (r : ℕ) := Fin r → ℤ

lemma extends_hom {i : G →+ H} (hi : Function.Injective i)
    {A : Type*} [AddCommGroup A] [DivisibleBy A ℤ] (f : G →+ A) :
    ∃ g : H →+ A, ∀ x, g (i x) = f x := by
  obtain ⟨g,h⟩ := (Module.Baer.of_divisible A).extension_property_addMonoidHom i hi f
  exact ⟨g,DFunLike.congr_fun h⟩

namespace Steps

def step (i : Fin r) : Steps r := Pi.single i 1

@[simp] lemma step_self (i : Fin r) : step i i = 1 := Pi.single_eq_same ..

lemma expand (x : Steps r) : ∑ i, x i • step i = x := by
  ext
  simp [step,Finset.sum_apply,Pi.single_apply]

def combine (b : Fin r → G) : Steps r →+ G where
  toFun x := ∑ i, x i • b i
  map_zero' := by simp
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]

@[simp] lemma combine_step (b : Fin r → G) (i) : combine b (step i) = b i := by
  simp [combine,step,Pi.single_apply]

lemma injective {b : Fin r → G} (hb : LinearIndependent ℤ b) :
    Function.Injective (combine b) := by
  rw [injective_iff_map_eq_zero]
  exact fun x hx => funext (Fintype.linearIndependent_iff.mp hb x hx)

lemma induction {motive : Steps r → Prop}
    (basis : ∀ i, motive (step i))
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (neg : ∀ x, motive x → motive (-x))
    (x : Steps r) : motive x := by
  let S : AddSubgroup (Steps r) :=
    { carrier := {x | motive x}
      zero_mem' := zero
      add_mem' := add _ _
      neg_mem' := neg _ }
  change x ∈ S
  rw [← expand x]
  exact S.sum_mem (fun i _ => S.zsmul_mem (basis i) _)

def tail : Steps (r+1) →+ Steps r where
  toFun x i := x i.succ
  map_zero' := rfl
  map_add' _ _ := rfl

def push : Steps r →+ Steps (r+1) where
  toFun x := Fin.cons 0 x
  map_zero' := by funext i; cases i using Fin.cases <;> simp
  map_add' _ _ := by funext i; cases i using Fin.cases <;> simp

lemma split (x : Steps (r+1)) : push (tail x) + x 0 • step 0 = x := by
  ext i; cases i using Fin.cases <;> simp [push,tail,step]

@[simp] lemma tail_push (x : Steps r) : tail (push x) = x := by
  ext; simp [tail,push]

@[simp] lemma tail_head : tail (r:=r) (step 0) = 0 := by
  ext; simp [tail,step]

end Steps

namespace Quadratic

variable {f : G → ℝ}

lemma comp (h : Quadratic f) (u : H →+ G) : Quadratic (fun x => f (u x)) := by
  intro x y; simp only [map_add,map_sub]; exact h _ _

lemma project (h : Quadratic f) {a : G} (ha : 0 < f a) :
    ∃ q : G → ℝ, ∃ l : G →+ ℝ, Quadratic q ∧ 0 < l a ∧
      (∀ x, f x = l x ^ 2 + q x) ∧ ∀ x (m : ℤ), q (x + m • a) = q x := by
  let s := Real.sqrt (f a)
  have pos : 0 < s := Real.sqrt_pos.mpr ha
  have sq : s^2 = f a := Real.sq_sqrt ha.le
  let l := (2*s)⁻¹ • h.diff a
  have rel (x) : h.diff a x = 2 * s * l x := by
    simp [l,← mul_assoc,pos.ne']
  have la : l a = s := by
    apply mul_left_cancel₀ (show 2*s ≠ 0 by positivity)
    rw [← rel,diff_apply,h.dbl,← sq]
    ring
  refine ⟨fun x => f x - l x ^ 2, l, ?_, by rwa [la], fun _ => by ring, ?_⟩
  · intro x y
    simp only [map_add,map_sub]
    linear_combination h x y
  · intro x m
    have e := h.diff_apply x (m • a)
    rw [map_zsmul,h.symm x,rel,h.zsmul,← sq] at e
    simp only [map_add,map_zsmul,la]
    simp only [zsmul_eq_mul] at *
    linear_combination -e

open Steps

variable {f : Steps r → ℝ}

lemma vanishes (h : Quadratic f)
    (h₁ : ∀ i, f (step i) = 0)
    (h₂ : ∀ i j, i ≠ j → f (step i + step j) = 0)
    (x) : f x = 0 := by
  have aux (u) (hd : ∀ i, h.diff u (step i) = 0) (v) : h.diff u v = 0 := by
    rw [← expand v]
    simp only [map_sum,map_zsmul,hd,smul_zero,Finset.sum_const_zero]
  have e : h.diff x x = 0 := by
    apply aux
    intro i; rw [h.symm]; apply aux
    intro j; rw [diff_apply]
    rcases eq_or_ne i j with rfl|ne
    · rw [h.dbl,h₁]; ring
    · rw [h₂ i j ne,h₁,h₁]; ring
  rw [diff_apply,h.dbl] at e
  linarith

lemma step_pos (h : Quadratic f)
    (hf : ∀ C, {x | f x ≤ C}.Finite) (i : Fin r) :
    0 < f (step i) := by
  by_contra! ne
  apply Set.infinite_univ (α:=ℤ)
  refine ((hf 0).image (fun x => x i)).subset fun m _ => ?_
  exact ⟨m • step i, (show f _ ≤ 0 by
    rw [h.zsmul]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ne), by simp⟩

lemma coordinates (h : Quadratic f)
    (hf : ∀ C, {x | f x ≤ C}.Finite) :
    ∃ v : Fin r → Steps r →+ ℝ, ∃ C,
      (∀ x, f x = ∑ i, v i x ^ 2) ∧
      ∀ t : Fin r → ℝ, ∃ x, ∑ i, (v i x - t i) ^ 2 ≤ C := by
  induction r with
  | zero =>
    exact ⟨0,0,fun x => by rw [Subsingleton.elim x 0,h.zero]; simp,
      fun _ => ⟨0,by simp⟩⟩
  | succ r ih =>
    obtain ⟨q,l,hq,pos,eq,per⟩ := h.project (h.step_pos hf 0)
    have desc (x) : q (push (tail x)) = q x := by
      rw [← per _ (x 0), Steps.split]
    have lift (y : Steps r) (s : ℝ) :
        ∃ x, tail x = y ∧ (l x - s)^2 ≤ l (step 0)^2 := by
      obtain ⟨m,⟨lo,hi⟩,_⟩ := existsUnique_add_zsmul_mem_Ico pos (l (push y)) s
      refine ⟨push y + m • step 0,?_,?_⟩
      · rw [map_add,map_zsmul,tail_push,tail_head,smul_zero,add_zero]
      · rw [map_add,map_zsmul]
        exact pow_le_pow_left₀ (by linarith) (by linarith) _
    obtain ⟨v,C,hv,hC⟩ := ih (hq.comp push) (by
      intro B
      refine ((hf (l (step 0)^2 + B)).image tail).subset ?_
      intro y hy
      obtain ⟨x,rfl,hx⟩ := lift y 0
      refine ⟨x,?_,rfl⟩
      change f x ≤ _
      rw [eq,← desc]
      exact add_le_add (by simpa using hx) hy)
    refine ⟨Fin.cons l (fun i => (v i).comp tail),l (step 0)^2 + C, ?_, ?_⟩
    · intro x
      rw [eq,← desc, hv, Fin.sum_univ_succ]
      simp
    · intro t
      obtain ⟨y,hy⟩ := hC (fun i => t i.succ)
      obtain ⟨x,rfl,hx⟩ := lift y (t 0)
      refine ⟨x, ?_⟩
      rw [Fin.sum_univ_succ]
      simpa only [Fin.cons_zero, Fin.cons_succ, AddMonoidHom.comp_apply] using add_le_add hx hy

lemma euclidean (h : Quadratic f)
    (hf : ∀ C, {x | f x ≤ C}.Finite)
    {a : Steps r →+ G} (ha : Function.Injective a) :
    ∃ u : G →+ EuclideanSpace ℝ (Fin r), ∃ C,
      (∀ x, f x = ‖u (a x)‖ ^ 2) ∧ ∀ t, ∃ x, dist (u (a x)) t ≤ C := by
  obtain ⟨v,C,hv,hC⟩ := h.coordinates hf
  choose w hw using fun i => extends_hom ha (v i)
  let u : G →+ EuclideanSpace ℝ (Fin r) :=
    { toFun := fun y => WithLp.toLp 2 (fun i => w i y)
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  have coord (x i) : u (a x) i = v i x := hw i x
  refine ⟨u, Real.sqrt C, ?_, ?_⟩
  · intro x; rw [hv, EuclideanSpace.norm_sq_eq]; simp [coord]
  · intro t
    obtain ⟨x,hx⟩ := hC t.ofLp
    refine ⟨x,Real.le_sqrt_of_sq_le ?_⟩
    rw [EuclideanSpace.dist_sq_eq]
    simpa [Real.dist_eq,coord] using hx

end Quadratic
end OAI.NumberTheory.RankCircuits.EC
