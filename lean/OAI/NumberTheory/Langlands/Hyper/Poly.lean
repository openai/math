module

public import OAI.NumberTheory.Langlands.Hyper.HyperSplit
public import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Polynomial rings as free signed extensions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

variable {k : Type} [Field k]
  {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {V : Type*} [AddCommGroup V] [Module k V]

namespace Grade

theorem From.mono {g : Grade k V} {n m} (h : g.From n) (l : m ≤ n) : g.From m :=
  fun _ hi _ hx => h (hi.trans_le l) hx

theorem from_pure [CharZero k] (i) : (Grade.pure k V i).From i :=
  fun _ hj _ hx => hx.zero_of_ne homog_pure hj.ne

end Grade

namespace Free

lemma from_zero [CharZero k] {a : Signed k A} {g : Grade k V}
    (ha : a.From 0) (hg : g.From 0) :
    (signed a g).From 0 := by
  intro i hi x hx
  revert hi
  refine homog_induction a g (P := fun i x => i < 0 → x = 0) ?_ ?_ ?_ ?_ i x hx
  · intro i x hx hi; rw [ha hi hx,map_zero]
  · intro i x hx hi; rw [hg hi hx,map_zero]
  · intro i x y _ _ hx hy hi; rw [hx hi,hy hi,add_zero]
  · intro i j x y _ _ hx hy hij
    by_cases hi : i < 0
    · rw [hx hi,zero_mul]
    · rw [hy (by omega),mul_zero]

def Braid (k : Type) [Field k] {B : Type*} [Ring B] [Algebra k B] (i j : ℤ) (x y : B) : Prop :=
  x*y = sgn k (i*j) • (y*x)

lemma Braid.symm {i j} {x y : B} (h : Braid k i j x y) : Braid k j i y x := by
  unfold Braid
  rw [h,mul_comm j i,Grade.sgn_sgn]

lemma Braid.mul {i j j'} {x y z : B} (h : Braid k i j x y) (l : Braid k i j' x z) :
    Braid k i (j+j') x (y*z) := by
  unfold Braid
  rw [← mul_assoc,h,smul_mul_assoc,mul_assoc,l,mul_smul_comm,mul_add,sgn_add,
    mul_smul,mul_assoc]

lemma valid_of_braid (a : Signed k A) (g : Grade k V) (f : A →ₐ[k] B) (u : V →ₗ[k] B)
    (hf : ∀ i j x y, g.Homog i x → a.Homog j y → Braid k i j (u x) (f y))
    (hu : ∀ i j x y, g.Homog i x → g.Homog j y → Braid k i j (u x) (u y)) :
    Valid a g f u := by
  intro i j x y hx hy
  change Braid k i j _ _
  induction hx with
  | left hx =>
    rw [subst_left]
    induction hy with
    | left hy =>
      rw [subst_left]
      unfold Braid
      rw [← map_mul,a.comm_sgn hx hy,map_smul,map_mul]
    | right hy => rw [subst_right]; exact (hf _ _ _ _ hy hx).symm
    | mul _ _ hx hy => rw [map_mul]; exact hx.mul hy
  | right hx =>
    rw [subst_right]
    induction hy with
    | left hy => rw [subst_left]; exact hf _ _ _ _ hx hy
    | right hy => rw [subst_right]; exact hu _ _ _ _ hx hy
    | mul _ _ hx hy => rw [map_mul]; exact hx.mul hy
  | mul _ _ hx hy =>
    rw [map_mul]
    exact (hx.symm.mul hy.symm).symm

end Free

/-- Algebra obtained by adjoining a space of commuting variables of degree two.
We use this also to mean the algebraic tensor product with a symmetric algebra:
it has the ordinary universal property, `Poly.adjoin`. -/
abbrev Poly (a : Signed k A) (V : Type*) [AddCommGroup V] [Module k V] :=
  Free a (Grade.pure k V 2)

lemma sgn_two_mul (i) : sgn k (2*i) = 1 := by rw [two_mul,sgn_add,sgn_sq]

namespace Poly

variable (a : Signed k A) (V : Type*) [AddCommGroup V] [Module k V] [CharZero k]

abbrev signed : Signed k (Poly a V) := Free.signed ..

lemma from_zero (ha : a.From 0) : (signed a V).From 0 :=
  Free.from_zero ha ((Grade.from_pure 2).mono (by decide))

abbrev C : a.Hom (signed a V) := Free.incl ..

variable {V}

/-- Variables. -/
abbrev X : V →ₗ[k] Poly a V := Free.gen ..

lemma homog (x : V) : (signed a V).Homog 2 (X a x) :=
  (Free.degree_gen _ _).pres Grade.homog_pure

lemma commute (x : V) (y : Poly a V) : X a x * y = y * X a x := by
  induction y using (signed a V).induction with
  | homog i y hy =>
    rw [(signed a V).comm_sgn (homog a x) hy,sgn_two_mul,one_smul]
  | add _ _ hx hy => rw [mul_add,add_mul,hx,hy]

lemma braid {i j : ℤ} {u : V →ₗ[k] B} {x y} (hx : (Grade.pure k V 2).Homog i x)
    (h : u x * y = y * u x) : Free.Braid k i j (u x) y := by
  unfold Free.Braid
  by_cases e : i = 2
  · rw [e,sgn_two_mul,one_smul,h]
  · simp [hx.zero_of_ne Grade.homog_pure e]

/-- The ordinary universal property. -/
theorem adjoin (f : A →ₐ[k] B) (u : V →ₗ[k] B)
    (hf : ∀ x y, u x * f y = f y * u x)
    (hu : ∀ x y, u x * u y = u y * u x) :
    ∃! p : Poly a V →ₐ[k] B,
      (∀ y, p (C a V y) = f y) ∧ (∀ x, p (X a x) = u x) := by
  have h := Free.valid_of_braid a (.pure k V 2) f u
    (fun _ _ _ _ hx _ => braid hx (hf ..))
    (fun _ _ _ _ hx _ => braid hx (hu ..))
  refine ⟨Free.eval h, ⟨Free.eval_base h,Free.eval_gen h⟩, ?_⟩
  rintro p ⟨hb,hg⟩
  ext x
  induction x using Free.induction a (.pure k V 2) with
  | base => rw [Free.eval_base]; exact hb _
  | gen => rw [Free.eval_gen]; exact hg _
  | mul _ _ hx hy => rw [map_mul,map_mul,hx,hy]
  | add _ _ hx hy => rw [map_add,map_add,hx,hy]

section Graded

variable {a} {b : Signed k B} (f : a.Hom b) (u : V →ₗ[k] B)
  (hu : ∀ x, b.Homog 2 (u x))

include hu in
def lift : (signed a V).Hom b :=
  Free.lift f u (Grade.degree_zero_iff.mpr fun t x => by rw [hu,Grade.pure_scale,map_smul])

lemma lift_C (x) : lift f u hu (C a V x) = f x := Free.lift_base ..

lemma lift_X (x) : lift f u hu (X a x) = u x := Free.lift_gen ..

end Graded

variable (ε : A →ₐ[k] k)

include ε in
lemma not_nilpotent {x : V} (hx : x ≠ 0) : ¬ IsNilpotent (X a x) := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero k hx
  obtain ⟨p,⟨_,hp⟩,_⟩ := adjoin a ε f (fun _ _ => mul_comm ..) (fun _ _ => mul_comm ..)
  exact fun h => hf ((hp x).symm.trans (h.map p).eq_zero)

include ε in
lemma mul_ne_zero {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) : X a x * X a y ≠ 0 := by
  have : ∃ f : V →ₗ[k] k, f x ≠ 0 ∧ f y ≠ 0 := by
    obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero k hx
    obtain ⟨g,hg⟩ := Module.Projective.exists_dual_ne_zero k hy
    by_cases h : f y = 0
    · by_cases l : g x = 0
      · exact ⟨f+g, by simp [h,l,hf,hg]⟩
      · exact ⟨g,l,hg⟩
    · exact ⟨f,hf,h⟩
  obtain ⟨f,hf,hg⟩ := this
  obtain ⟨p,⟨_,hp⟩,_⟩ := adjoin a ε f (fun _ _ => mul_comm ..) (fun _ _ => mul_comm ..)
  exact fun e => _root_.mul_ne_zero hf hg (by rw [← hp,← hp,← map_mul,e,map_zero])

end Poly
end OAI.NumberTheory.Langlands.Hyper
