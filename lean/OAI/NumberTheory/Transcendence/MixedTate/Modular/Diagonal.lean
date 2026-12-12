module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.KernelDescent
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Basic

/-!
# The diagonal map

We define the operator
`L : K ⟶ℤ K × K`
determined by an integral combination of scalar multiplications and by a
diamond. We describe its pullback on forms. The order is chosen so that
the first factor is pulled by the scale and *then* differenced by the
diamond.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CongruenceSubgroup FreeAbelianGroup

namespace OAI.NumberTheory.Transcendence.MixedTate.Kernel

open Analytic Form Elliptic

section

variable {A B C : SchFT ℚ}

/-- Pair of two formal arrows. -/
def paired : (A ⟶ℤ B) →+ (A ⟶ℤ C) →+ (A ⟶ℤ B.prod C) :=
  lift (fun f => map (SFT.pair f))

theorem paired_of (f : A ⟶ B) (g : A ⟶ C) :
    paired (of f) (of g) = of (SFT.pair f g) := by simp [paired, map_of_apply]

/-- Pull differential forms by a formal arrow. -/
def formPull : (A ⟶ℤ B) →+ QForm B →ₗ[ℂ] QForm A :=
  lift (fun f => (QPull f).toLinearMap)

theorem formPull_of (f : A ⟶ B) (x) : formPull (of f) x = QPull f x := by simp [formPull]

theorem formPull_comp_of (f : A ⟶ B) (g : B ⟶ℤ C) (x) :
    formPull (ZArrow.comp (of f) g) x = QPull f (formPull g x) := by
  induction g using FreeAbelianGroup.induction_on <;> simp [*, formPull_of, QPull_comp]

/-- Cross product of forms. -/
def prodForm (x : QForm B) (y : QForm C) : QForm (B.prod C) :=
  QPull (B.fst C) x * QPull (B.snd C) y

theorem formPull_paired (f : A ⟶ℤ B) (g : A ⟶ℤ C) (x y) :
    formPull (paired f g) (prodForm x y) = formPull f x * formPull g y := by
  induction f using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp [ih]
  | add _ _ h k => simp [h,k,add_mul]
  | of f =>
    induction g using FreeAbelianGroup.induction_on with
    | zero => simp
    | neg _ ih => simp [ih]
    | add _ _ h k => simp [h,k,mul_add]
    | of g => simp [paired_of, formPull_of, prodForm, ← QPull_comp]

theorem prodFormDeg {x : QForm B} {y : QForm C} {i j : ℤ} (hx : x.HasDeg i) (hy : y.HasDeg j) :
    (prodForm x y).HasDeg (i + j) :=
  (hx.pull ..).mul (hy.pull ..)

theorem prodForm_closed {x : QForm B} {y : QForm C} (hx : d x = 0) (hy : d y = 0) :
    d (prodForm x y) = 0 := by
  simp [prodForm, d_mul, ← QPull_d, hx, hy]

theorem bar_prodForm (x : QForm B) (y : QForm C) :
    bar (prodForm x y) = prodForm (bar x) (bar y) := by simp [prodForm, QPull_bar]

theorem prodForm_smul (c c' : ℂ) (x : QForm B) (y : QForm C) :
    prodForm (c • x) (c' • y) = (c * c') • prodForm x y := by
  rw [prodForm, prodForm, map_smul, map_smul, smul_mul_smul_comm]

end

def weight (m : ℕ) : FreeAbelianGroup ℤ →+ ℤ :=
  lift (fun a => a^m)

variable {M : ℕ} (X : Model M) (m : ℕ) (γ : Gamma0 M)

abbrev square := (X.kuga m).prod (X.kuga m)

def scale : FreeAbelianGroup ℤ →+ (X.kuga m ⟶ℤ X.kuga m) :=
  map (fun a => X.kScale (fun _ => a))

theorem scale_of (a) : scale X m (of a) = of (X.kScale (fun _ => a)) :=
  map_of_apply ..

variable (z : FreeAbelianGroup ℤ)

def diffScale : X.kuga m ⟶ℤ X.kuga m :=
  scale X m z - ZArrow.comp (of (X.kDiamond γ m)) (scale X m z)

/-- L, explicitly as a formal arrow. -/
def diagonal : X.kuga m ⟶ℤ square X m :=
  paired (diffScale X m γ z) (scale X m z)

def Scales (x : QForm (X.kuga m)) : Prop :=
  ∀ a : ℤ, QPull (X.kScale (fun _ => a)) x = (a : ℂ)^m • x

variable {X m} {x y : QForm (X.kuga m)}

theorem Scales.pull (hx : Scales X m x) :
    formPull (scale X m z) x = (weight m z : ℂ) • x := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp [ih]
  | add _ _ h k => simp [h,k,add_smul]
  | of a => simp [weight, scale_of, formPull_of, hx a]

theorem Scales.bar (hx : Scales X m x) : Scales X m (bar x) := by
  intro a; rw [QPull_bar, hx, bar_smul, map_pow, map_intCast]

theorem formPull_diagonal (hx : Scales X m x) (hy : Scales X m y) :
    formPull (diagonal X m γ z) (prodForm x y) =
      (weight m z : ℂ)^2 • ((x - QPull (X.kDiamond γ m) x) * y) := by
  rw [diagonal, formPull_paired, diffScale, map_sub, LinearMap.sub_apply,
    formPull_comp_of, hx.pull, hy.pull, map_smul, ← smul_sub, smul_mul_smul_comm, sq]

end OAI.NumberTheory.Transcendence.MixedTate.Kernel
