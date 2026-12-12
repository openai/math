module

public import OAI.NumberTheory.Transcendence.Deep.ATower.Finite
public import Mathlib.RingTheory.Flat.Localization

/-!
# Rational adic limits

API for the tensor-with-ℚp of the limit of an adic tower, its maps
and pairings. To prove multilinear identities, use
`obtain ⟨q,x,rfl⟩ := A.exists_tmul ...`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.ATower

open scoped TensorProduct nonZeroDivisors

variable {p : ℕ} [Fact p.Prime]
variable (A : ATower p)

/-- Rational adic limit. -/
abbrev Rat := ℚ_[p] ⊗[ℤ_[p]] A.Lim

def toRat : A.Lim →ₗ[ℤ_[p]] A.Rat :=
  TensorProduct.mk _ _ _ 1


instance : IsLocalizedModule (ℤ_[p])⁰ A.toRat := by
  unfold toRat
  infer_instance

lemma exists_smul_toRat (x : A.Rat) :
    ∃ (q : ℚ_[p]) (y : A.Lim), x = q • A.toRat y := by
  obtain ⟨⟨y, s⟩, e⟩ := IsLocalizedModule.surj (ℤ_[p])⁰ A.toRat x
  exact ⟨(algebraMap _ ℚ_[p] s.val)⁻¹, y, by
    rw [← e, Submonoid.smul_def, ← IsScalarTower.algebraMap_smul ℚ_[p] s.val,
      inv_smul_smul₀ (IsLocalization.map_units ℚ_[p] s).ne_zero]⟩

lemma smul_toRat (q : ℚ_[p]) (x : A.Lim) :
    q • A.toRat x = q ⊗ₜ x := by simp [toRat, TensorProduct.smul_tmul']

lemma exists_tmul (x : A.Rat) :
    ∃ (q : ℚ_[p]) (y : A.Lim), x = q ⊗ₜ y := by
  obtain ⟨q, y, rfl⟩ := A.exists_smul_toRat x
  exact ⟨q, y, A.smul_toRat q y⟩

variable {A} {B C D : ATower p}

namespace Hom

instance : Zero (A.Hom B) := ⟨⟨fun _ => 0, by simp⟩⟩
instance : Add (A.Hom B) := ⟨fun f g => ⟨f.f + g.f, by simp⟩⟩
instance : Neg (A.Hom B) := ⟨fun f => ⟨-f.f, by simp⟩⟩
instance : Sub (A.Hom B) := ⟨fun f g => ⟨f.f - g.f, by simp⟩⟩
instance : SMul ℕ (A.Hom B) := ⟨fun n f => ⟨n • f.f, by simp⟩⟩
instance : SMul ℤ (A.Hom B) := ⟨fun n f => ⟨n • f.f, by simp⟩⟩
instance : SMul ℤ_[p] (A.Hom B) := ⟨fun r f => ⟨r • f.f, by simp⟩⟩

lemma f_injective : Function.Injective (f : A.Hom B → _) := by
  intro _ _ h
  exact ext fun n => DFunLike.congr_fun (congrFun h n)

instance : AddCommGroup (A.Hom B) :=
  f_injective.addCommGroup f rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module ℤ_[p] (A.Hom B) :=
  Function.Injective.module _ (⟨⟨f, rfl⟩, fun _ _ => rfl⟩ : A.Hom B →+ _)
    f_injective (fun _ _ => rfl)

@[simp] lemma zero_f (n : ℕ) :
    (0 : A.Hom B).f n = 0 := rfl
@[simp] lemma neg_f (f : A.Hom B) (n : ℕ) :
    (-f).f n = -f.f n := rfl
@[simp] lemma add_f (f g : A.Hom B) (n : ℕ) :
    (f+g).f n = f.f n + g.f n := rfl
@[simp] lemma sub_f (f g : A.Hom B) (n : ℕ) :
    (f-g).f n = f.f n - g.f n := rfl
@[simp] lemma nsmul_f (k : ℕ) (f : A.Hom B) (n : ℕ) :
    (k • f).f n = k • f.f n := rfl
@[simp] lemma zsmul_f (k : ℤ) (f : A.Hom B) (n : ℕ) :
    (k • f).f n = k • f.f n := rfl
@[simp] lemma smul_f (k : ℤ_[p]) (f : A.Hom B) (n : ℕ) :
    (k • f).f n = k • f.f n := rfl
@[simp] lemma zero_lim :
    (0 : A.Hom B).lim = 0 := rfl
@[simp] lemma neg_lim (f : A.Hom B) :
    (-f).lim = -f.lim := rfl
@[simp] lemma add_lim (f g : A.Hom B) :
    (f+g).lim = f.lim + g.lim := rfl
@[simp] lemma sub_lim (f g : A.Hom B) :
    (f-g).lim = f.lim - g.lim := rfl
@[simp] lemma nsmul_lim (k : ℕ) (f : A.Hom B) :
    (k • f).lim = k • f.lim := rfl
@[simp] lemma zsmul_lim (k : ℤ) (f : A.Hom B) :
    (k • f).lim = k • f.lim := rfl
@[simp] lemma smul_lim (k : ℤ_[p]) (f : A.Hom B) :
    (k • f).lim = k • f.lim := rfl

@[simp] lemma f_apply_smul (f : A.Hom B) (n : ℕ) (k : ℤ_[p]) (x : A n) :
    f.f n (k • x) = k • f.f n x :=
  adic_smul _ _ _

@[simp] lemma id_comp (f : A.Hom B) : (id B).comp f = f := rfl
@[simp] lemma comp_id (f : A.Hom B) : f.comp (id A) = f := rfl
@[simp] lemma comp_assoc (h : C.Hom D) (g : B.Hom C) (f : A.Hom B) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

@[simp] lemma zero_comp (f : A.Hom B) :
    (0 : B.Hom C).comp f = 0 := rfl
@[simp] lemma comp_zero (g : B.Hom C) :
    g.comp (0 : A.Hom B) = 0 := by ext; simp
@[simp] lemma add_comp (g h : B.Hom C) (f : A.Hom B) :
    (g+h).comp f = g.comp f + h.comp f := rfl
@[simp] lemma comp_add (h : B.Hom C) (f g : A.Hom B) :
    h.comp (f+g) = h.comp f + h.comp g := by ext; simp
@[simp] lemma neg_comp (g : B.Hom C) (f : A.Hom B) :
    (-g).comp f = -g.comp f := rfl
@[simp] lemma comp_neg (g : B.Hom C) (f : A.Hom B) :
    g.comp (-f) = -g.comp f := by ext; simp

def rat (f : A.Hom B) : A.Rat →ₗ[ℚ_[p]] B.Rat :=
  f.lim.baseChange _

@[simp] lemma rat_tmul (f : A.Hom B) (q : ℚ_[p]) (x : A.Lim) :
    f.rat (q ⊗ₜ x) = q ⊗ₜ f.lim x :=
  LinearMap.baseChange_tmul ..

@[simp] lemma rat_toRat (f : A.Hom B) (x : A.Lim) :
    f.rat (A.toRat x) = B.toRat (f.lim x) :=
  f.rat_tmul 1 x

@[simp] lemma id_rat : (id A).rat = LinearMap.id := by simp [rat]

@[simp] lemma comp_rat (g : B.Hom C) (f : A.Hom B) :
    (g.comp f).rat = g.rat ∘ₗ f.rat := by simp [rat, LinearMap.baseChange_comp]

def limLinear : A.Hom B →ₗ[ℤ_[p]] A.Lim →ₗ[ℤ_[p]] B.Lim where
  toFun := lim
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma limLinear_apply (f : A.Hom B) : limLinear f = f.lim := rfl

def ratLinear : A.Hom B →ₗ[ℤ_[p]] A.Rat →ₗ[ℚ_[p]] B.Rat :=
  LinearMap.baseChangeHom .. ∘ₗ limLinear

@[simp] lemma ratLinear_apply (f : A.Hom B) : ratLinear f = f.rat := rfl

@[simp] lemma zero_rat :
    (0 : A.Hom B).rat = 0 :=
  map_zero (ratLinear (A := A) (B := B))
@[simp] lemma neg_rat (f : A.Hom B) :
    (-f).rat = -f.rat :=
  map_neg (ratLinear (A := A) (B := B)) ..
@[simp] lemma add_rat (f g : A.Hom B) :
    (f+g).rat = f.rat + g.rat :=
  map_add (ratLinear (A := A) (B := B)) ..
@[simp] lemma sub_rat (f g : A.Hom B) :
    (f-g).rat = f.rat - g.rat :=
  map_sub (ratLinear (A := A) (B := B)) ..
@[simp] lemma nsmul_rat (k : ℕ) (f : A.Hom B) :
    (k • f).rat = k • f.rat :=
  map_nsmul (ratLinear (A := A) (B := B)) ..
@[simp] lemma zsmul_rat (k : ℤ) (f : A.Hom B) :
    (k • f).rat = k • f.rat :=
  map_zsmul (ratLinear (A := A) (B := B)) ..
@[simp] lemma smul_rat (k : ℤ_[p]) (f : A.Hom B) :
    (k • f).rat = k • f.rat :=
  map_smul (ratLinear (A := A) (B := B)) ..

local instance : Module.Flat ℤ_[p] ℚ_[p] := IsLocalization.flat _ ℤ_[p]⁰

lemma rat_injective (f : A.Hom B) (hf : ∀ n, Function.Injective (f.f n)) :
    Function.Injective f.rat :=
  Module.Flat.lTensor_preserves_injective_linearMap _ (f.lim_injective hf)

lemma rat_surjective [∀ n, Finite (A n)] (f : A.Hom B)
    (hf : ∀ n, Function.Surjective (f.f n)) :
    Function.Surjective f.rat :=
  LinearMap.baseChange_surjective _ (f.lim_surjective hf)

lemma rat_bijective (f : A.Hom B) (hf : ∀ n, Function.Bijective (f.f n)) :
    Function.Bijective f.rat :=
  ⟨f.rat_injective (fun n => (hf n).1),
   LinearMap.baseChange_surjective _ (f.lim_bijective hf).2⟩

lemma rat_exact [∀ n, Finite (A n)]
    (f : A.Hom B) (g : B.Hom C)
    (h : ∀ n, Function.Exact (f.f n) (g.f n)) :
    Function.Exact f.rat g.rat :=
  Module.Flat.lTensor_exact ℚ_[p] (lim_exact f g h)

def limEquiv (f : A.Hom B) (hf : ∀ n, Function.Bijective (f.f n)) :
    A.Lim ≃ₗ[ℤ_[p]] B.Lim :=
  LinearEquiv.ofBijective f.lim (f.lim_bijective hf)

def ratEquiv (f : A.Hom B) (hf : ∀ n, Function.Bijective (f.f n)) :
    A.Rat ≃ₗ[ℚ_[p]] B.Rat :=
  LinearEquiv.ofBijective f.rat (f.rat_bijective hf)

@[simp] lemma limEquiv_apply (f : A.Hom B) (hf) (x : A.Lim) :
    f.limEquiv hf x = f.lim x := rfl
@[simp] lemma ratEquiv_apply (f : A.Hom B) (hf) (x : A.Rat) :
    f.ratEquiv hf x = f.rat x := rfl

end Hom

/-- Bilinear morphisms of towers. -/
structure BiHom (A B C : ATower p) where
  f (n : ℕ) : A n →+ B n →+ C n
  comm {m n : ℕ} (h : m ≤ n) (x : A n) (y : B n) :
    C.map h (f n x y) = f m (A.map h x) (B.map h y)

attribute [simp] BiHom.comm

namespace BiHom

@[ext] lemma ext {f g : A.BiHom B C} (h : ∀ n x y, f.f n x y = g.f n x y) :
    f = g := by
  cases f; cases g
  exact mk.injEq .. |>.mpr (funext fun n => AddMonoidHom.ext fun x =>
    AddMonoidHom.ext (h n x))

def flip (f : A.BiHom B C) : B.BiHom A C where
  f n := (f.f n).flip
  comm h y x := f.comm h x y

@[simp] lemma flip_f (f : A.BiHom B C) (n : ℕ) (x : A n) (y : B n) :
    f.flip.f n y x = f.f n x y := rfl

@[simp] lemma flip_flip (f : A.BiHom B C) : f.flip.flip = f := rfl

def applyHom (f : A.BiHom B C) (x : A.Lim) : B.Hom C where
  f n := f.f n (x n)
  comm := by simp

@[simp] lemma applyHom_f (f : A.BiHom B C) (x : A.Lim) (n : ℕ) :
    (f.applyHom x).f n = f.f n (x n) := rfl

def lim (f : A.BiHom B C) : A.Lim →ₗ[ℤ_[p]] B.Lim →ₗ[ℤ_[p]] C.Lim where
  toFun x := (f.applyHom x).lim
  map_add' x x' := LinearMap.ext fun y =>
    ((f.flip.applyHom y).lim.map_add x x')
  map_smul' r x := LinearMap.ext fun y =>
    ((f.flip.applyHom y).lim.map_smul r x)

@[simp] lemma lim_apply (f : A.BiHom B C) (x : A.Lim) (y : B.Lim) (n : ℕ) :
    f.lim x y n = f.f n (x n) (y n) := rfl

@[simp] lemma flip_lim (f : A.BiHom B C) : f.flip.lim = f.lim.flip := rfl

@[simp] lemma applyHom_lim (f : A.BiHom B C) (x : A.Lim) :
    (f.applyHom x).lim = f.lim x := rfl

def rat (f : A.BiHom B C) : A.Rat →ₗ[ℚ_[p]] B.Rat →ₗ[ℚ_[p]] C.Rat :=
  (LinearMap.baseChangeHom .. ∘ₗ f.lim).liftBaseChange _

@[simp] lemma rat_tmul (f : A.BiHom B C) (q r : ℚ_[p]) (x : A.Lim) (y : B.Lim) :
    f.rat (q ⊗ₜ x) (r ⊗ₜ y) = (q*r) ⊗ₜ f.lim x y := by
  simp [rat, TensorProduct.smul_tmul']

@[simp] lemma rat_toRat (f : A.BiHom B C) (x : A.Lim) (y : B.Lim) :
    f.rat (A.toRat x) (B.toRat y) = C.toRat (f.lim x y) := by
  simp [toRat]

@[simp] lemma flip_rat (f : A.BiHom B C) : f.flip.rat = f.rat.flip := by
  refine LinearMap.ext fun y => LinearMap.ext fun x => ?_
  obtain ⟨q, x, rfl⟩ := A.exists_tmul x
  obtain ⟨r, y, rfl⟩ := B.exists_tmul y
  simp [mul_comm q r]

@[simp] lemma applyHom_rat (f : A.BiHom B C) (x : A.Lim) :
    (f.applyHom x).rat = f.rat (A.toRat x) := by
  simp [toRat, rat, Hom.rat]

variable {A' B' C' : ATower p} {b : A.BiHom B C} {b' : A'.BiHom B' C'}
  {f : A.Hom A'} {g : B.Hom B'} {h : C.Hom C'}

def Maps (b : A.BiHom B C) (b' : A'.BiHom B' C')
    (f : A.Hom A') (g : B.Hom B') (h : C.Hom C') : Prop :=
  ∀ (n : ℕ) (x : A n) (y : B n),
    h.f n (b.f n x y) = b'.f n (f.f n x) (g.f n y)

lemma Maps.lim (e : b.Maps b' f g h) (x : A.Lim) (y : B.Lim) :
    h.lim (b.lim x y) = b'.lim (f.lim x) (g.lim y) :=
  Lim.ext fun n => e n (x n) (y n)

lemma Maps.rat (e : b.Maps b' f g h) (x : A.Rat) (y : B.Rat) :
    h.rat (b.rat x y) = b'.rat (f.rat x) (g.rat y) := by
  obtain ⟨q, x, rfl⟩ := A.exists_tmul x
  obtain ⟨r, y, rfl⟩ := B.exists_tmul y
  simp [e.lim]

end BiHom

end OAI.NumberTheory.Transcendence.Deep.ATower
