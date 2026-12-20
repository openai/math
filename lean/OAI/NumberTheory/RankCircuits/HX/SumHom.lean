/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Sum

/-!
# Morphism sums and biproducts
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {I : NSA.Obj.{0}} [G.Small I]
variable {X Y Z : C.Obj} {A B : I → C.Obj}


def Hom.sum (f : I → (X ⟶ₕ Y)) : X ⟶ₕ Y :=
  (Hom.codiag I Y).comp (pi f)

scoped notation3 "∑ₕ " (...) ", " r:67:(scoped f => Hom.sum f) => r

namespace Hom
open Obj

@[legal] theorem legal_sum : Legal (@sum G kx C) := by unfold sum; legal

variable {f g : I → (X ⟶ₕ Y)}

@[simp] theorem sum_apply [s.q.Small I] {x : X.El s} (hf : Legal f := by legal) :
    (∑ₕ i, f i) x = ∑ₑ i, f i x := by
  rw [sum,comp_apply,pi_apply]; rfl

theorem sum_congr (h : ∀ i, f i = g i) : (∑ₕ i, f i) = ∑ₕ i, g i :=
  congrArg sum (funext h)

@[simp] theorem sum_zero : (∑ₕ _ : I, (0 : X ⟶ₕ Y)) = 0 := by
  ext; simp (disch := licit)

theorem sum_add (hf : Legal f := by legal) (hg : Legal g := by legal) :
    (∑ₕ i, (f i + g i)) = (∑ₕ i, f i) + ∑ₕ i, g i := by
  ext; simp (disch := licit) [El.sum_add]

theorem sum_neg (hf : Legal f := by legal) :
    (∑ₕ i, -f i) = -(∑ₕ i, f i) := by
  ext; simp (disch := licit) [El.sum_neg]


theorem sum_sub (hf : Legal f := by legal) (hg : Legal g := by legal) :
    (∑ₕ i, (f i - g i)) = (∑ₕ i, f i) - ∑ₕ i, g i := by
  ext; simp (disch := licit) [El.sum_sub]

theorem sum_comp (a : Z ⟶ₕ X) (hf : Legal f := by legal) :
    (∑ₕ i, f i).comp a = ∑ₕ i, (f i).comp a := by
  ext; simp (disch := licit)

theorem comp_sum (b : Y ⟶ₕ Z) (hf : Legal f := by legal) :
    b.comp (∑ₕ i, f i) = ∑ₕ i, b.comp (f i) := by
  ext; simp (disch := licit) [apply_sum]

theorem sum_comm {J : NSA.Obj.{0}} [G.Small J] {a : I → J → (X ⟶ₕ Y)}
    (ha : Legal a := by legal) :
    (∑ₕ i, ∑ₕ j, a i j) = ∑ₕ j, ∑ₕ i, a i j := by
  ext; simp (disch := licit); rw [El.sum_comm]

theorem sum_eq_single (i : I) (h : ∀ j, j ≠ i → f j = 0) :
    (∑ₕ j, f j) = f i := by
  classical
  have hf : Legal f := by
    rw [show f = fun j => if j = i then f i else 0 by
      funext j; split; · subst j; rfl
      exact h _ ‹_›]
    legal
  ext
  rw [sum_apply,El.sum_eq_single i]
  intro j hj; simp [h j hj]


@[simp] theorem sum_ite_eq [DecidableEq I] (i : I) (f : I → (X ⟶ₕ Y)) :
    (∑ₕ j, if j = i then f j else 0) = f i := by
  rw [sum_eq_single i (by simp +contextual),ite_eq_left rfl]

@[simp] theorem sum_ite_eq' [DecidableEq I] (i : I) (f : I → (X ⟶ₕ Y)) :
    (∑ₕ j, if i = j then f j else 0) = f i := by
  rw [sum_eq_single i (by intro j h; simp [Ne.symm h]),ite_eq_left rfl]

theorem sum_single_eval (A : I → C.Obj) (hA : Legal A := by legal) :
    (∑ₕ i, (single A i).comp (eval A i)) = id _ := by
  ext x : 1
  simp (disch := licit)

theorem pi_left_ext {f g : (Πₕ i, A i) ⟶ₕ X}
    (h : ∀ i, f.comp (single A i) = g.comp (single A i))
    (hA : Legal A := by legal) : f = g := by
  ext x
  rw [← El.sum_single_eval x, apply_sum f, apply_sum g]
  apply El.sum_congr
  intro i; rw [← comp_apply,h,comp_apply]

def copi (f : ∀ i, A i ⟶ₕ X) : (Πₕ i, A i) ⟶ₕ X :=
  ∑ₕ i, (f i).comp (eval A i)

@[legal] theorem legal_copi : Legal (@copi G kx C) := by unfold copi; legal


theorem copi_apply [s.q.Small I] {f : ∀ i, A i ⟶ₕ X} {x : (Πₕ i, A i).El s}
    (hA : Legal A := by legal) (hf : Legal f := by legal) :
    copi f x = ∑ₑ i, f i (x.eval i) := by simp (disch := licit) [copi]

@[simp] theorem copi_comp_single {f : ∀ i, A i ⟶ₕ X} {i : I}
    (hA : Legal A := by legal) (hf : Legal f := by legal) :
    (copi f).comp (single A i) = f i := by
  ext; rw [comp_apply,copi_apply,El.sum_eq_single i, eval_single_self]
  intro j h; rw [eval_single_of_ne h,apply_zero]

@[simp] theorem copi_single {f : ∀ i, A i ⟶ₕ X} {i : I} {x : (A i).El s}
    (hA : Legal A := by legal) (hf : Legal f := by legal) :
    copi f (single A i x) = f i x := by rw [← comp_apply,copi_comp_single]

theorem copi_eta (f : (Πₕ i, A i) ⟶ₕ X) (hA : Legal A := by legal) :
    copi (fun i => f.comp (single A i)) = f :=
  pi_left_ext (fun _ => copi_comp_single ..)

theorem copi_comp_pi {f : ∀ i, A i ⟶ₕ Y} {g : ∀ i, X ⟶ₕ A i}
    (hA : Legal A := by legal) (hf : Legal f := by legal) (hg : Legal g := by legal) :
    (copi f).comp (pi g) = ∑ₕ i, (f i).comp (g i) := by
  ext; simp (disch := licit) [copi_apply]


@[simp] theorem block_single {f : ∀ i, A i ⟶ₕ B i} {i : I} {x : (A i).El s}
    (hA : Legal A := by legal) (hB : Legal B := by legal) (hf : Legal f := by legal) :
    block f (single A i x) = single B i (f i x) := by
  have e : (block f).comp (single A i) = (single B i).comp (f i) := by
    ext y j; rw [comp_apply,comp_apply,eval_block]
    by_cases h : j = i
    · subst j; rw [eval_single_self,eval_single_self]
    · rw [eval_single_of_ne h,eval_single_of_ne h,apply_zero]
  rw [← comp_apply,e,comp_apply]

end Hom
end OAI.NumberTheory.RankCircuits.HX
