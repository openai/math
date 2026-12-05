module
public import OAI.Yamabe.Cohomology.Cochains
import Mathlib.Tactic.Abel

namespace OAI

/-!
# Prism homotopy
We give the elementary prism operator and its laws for raw Alexander-Spanier
cochains (functions on all nonempty strings). The operator is normalized to
vanish for equal endpoint maps.
-/

namespace Yamabe.Cohomology.AlexanderSpanier.TupleCochain

noncomputable section

variable {W X Y Z : Type*}

private def prismAux (f g : X → Y) (a : TupleCochain Y) (x : X) : List X → ℚ
  | [] => (prepend (f x) a).run (g x) []
  | y :: l =>
      (pull g (prepend (g x) (prepend (f x) a))).run y l - prismAux f g (prepend (f x) a) y l

private def kAux (f g : X → Y) (a : TupleCochain Y) : TupleCochain X := ⟨prismAux f g a⟩

@[simp] private lemma kAux_nil (f g : X → Y) (a x) :
    (kAux f g a).run x [] = (prepend (f x) a).run (g x) [] := rfl

@[simp] private lemma S_kAux (f g : X → Y) (a x) :
    prepend x (kAux f g a) = pull g (prepend (g x) (prepend (f x) a)) - kAux f g (prepend (f x) a) := rfl

private def k (f g : X → Y) : TupleCochain Y →ₗ[ℚ] TupleCochain X where
  toFun := kAux f g
  map_add' a b := by
    ext x l
    induction l generalizing x a b with
    | nil => simp
    | cons y l ih => simp [run_cons, ih]; abel
  map_smul' r a := by
    rw [RingHom.id_apply]
    ext x l
    induction l generalizing x a with
    | nil => simp
    | cons y l ih => simp [run_cons, ih, mul_sub]

@[simp] private lemma k_nil (f g : X → Y) (a x) :
    (k f g a).run x [] = (prepend (f x) a).run (g x) [] := rfl

@[simp] private lemma S_k (f g : X → Y) (a x) :
    prepend x (k f g a) = pull g (prepend (g x) (prepend (f x) a)) - k f g (prepend (f x) a) := rfl

@[simp] private lemma k_one (f g : X → Y) : k f g 1 = 0 := by
  ext x l
  cases l <;> simp [run_cons]

private lemma d_k (f g : X → Y) (a) :
    k f g (d a) = pull g a - pull f a - d (k f g a) := by
  ext x l
  induction l generalizing x a with
  | nil => simp
  | cons y l ih =>
    simp [run_cons, ih, ← pull_d]
    abel

private lemma k_p (f g : X → Y) (i : ℤ) (a) :
    k f g (p i a) = p (i - 1) (k f g a) := by
  ext x l
  induction l generalizing x i a with
  | nil => simp [p_nil]
  | cons y l ih => simp [run_cons, pull_p, ih]

private lemma pull_k (h : W → X) (f g : X → Y) (a) :
    pull h (k f g a) = k (f ∘ h) (g ∘ h) a := by
  ext x l
  induction l generalizing x a with
  | nil => simp
  | cons y l ih => simp [run_cons, pull_comp, ih]

private lemma k_pull (f g : X → Y) (h : Y → Z) (a) :
    k f g (pull h a) = k (h ∘ f) (h ∘ g) a := by
  ext x l
  induction l generalizing x a with
  | nil => simp
  | cons y l ih => simp [run_cons, pull_comp, ih]

public section

/-- Normalized prism homotopy. -/
def prism (f g : X → Y) : TupleCochain Y →ₗ[ℚ] TupleCochain X := k f g - k f f

@[simp] theorem prism_self (f : X → Y) : prism f f = 0 := by simp [prism]

theorem d_prism (f g : X → Y) (a) :
    d (prism f g a) + prism f g (d a) = pull g a - pull f a := by
  simp [prism, d_k]

theorem prism_p (f g : X → Y) (i : ℤ) (a) :
    prism f g (p i a) = p (i-1) (prism f g a) := by simp [prism, k_p]

theorem pull_prism (h : W → X) (f g : X → Y) (a) :
    pull h (prism f g a) = prism (f ∘ h) (g ∘ h) a := by simp [prism, pull_k]

theorem prism_pull (f g : X → Y) (h : Y → Z) (a) :
    prism f g (pull h a) = prism (h ∘ f) (h ∘ g) a := by simp [prism, k_pull]

theorem vanish_prism {f g : X → Y} {s : Set X} {t : Set Y} {a : TupleCochain Y}
    (hf : Set.MapsTo f s t) (hg : Set.MapsTo g s t) (ha : a.vanish t) :
    (prism f g a).vanish s := by
  let f' : s → t := fun x => ⟨f x, hf x.property⟩
  let g' : s → t := fun x => ⟨g x, hg x.property⟩
  rw [vanish_iff, pull_prism]
  change prism (Subtype.val ∘ f') (Subtype.val ∘ g') a = 0
  rw [← prism_pull, (vanish_iff _ _).1 ha, map_zero]

end

end
end Yamabe.Cohomology.AlexanderSpanier.TupleCochain

end OAI
