module

public import OAI.NumberTheory.RankCircuits.XL.Auto.FixedAdd
public import OAI.NumberTheory.RankCircuits.XL.Auto.Gamma

/-!
# Smooth sections
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

/-- Sections equivariant for the rational action. -/
structure Sect (X : Type*) [MulAction QG X] where
  toFun : GA → X
  equivariance : ∀ γ g, toFun (irat γ * g) = γ • toFun g
  smooth : ∀ᶠ u in 𝓝 1, ∀ g, toFun (g * u) = toFun g

namespace Sect

section

variable {X Y : Type*} [MulAction QG X] [MulAction QG Y]

instance : FunLike (Sect X) GA X where
  coe := toFun
  coe_injective := by
    rintro ⟨⟩ ⟨⟩ h
    cases h; rfl

@[simp] lemma toFun_eq_coe (s : Sect X) : s.toFun = s := rfl

@[simp] lemma mk_apply (f : GA → X) (e s) (g : GA) :
    (⟨f,e,s⟩ : Sect X) g = f g := rfl

@[ext] lemma ext {s t : Sect X} (h : ∀ g, s g = t g) : s = t := DFunLike.ext _ _ h

lemma equiv (s : Sect X) (γ : QG) (g : GA) :
    s (irat γ * g) = γ • s g := s.equivariance γ g


def shift (a : GA) (s : Sect X) : Sect X where
  toFun g := s (g*a)
  equivariance γ g := by rw [mul_assoc, equiv]
  smooth := by
    have t : Tendsto (fun u => a⁻¹ * u * a) (𝓝 1) (𝓝 1) := by
      simpa using ((continuous_id'.tendsto (1 : GA)).const_mul a⁻¹).mul_const a
    filter_upwards [t.eventually s.smooth] with u h
    intro g
    simpa [mul_assoc] using h (g*a)

instance : MulAction GA (Sect X) where
  smul := shift
  one_smul s := Sect.ext fun g => congrArg s (mul_one g)
  mul_smul a b s := Sect.ext fun g => congrArg s (mul_assoc g a b).symm

@[simp] lemma shift_apply (a : GA) (s : Sect X) (g : GA) :
    (a • s) g = s (g * a) := rfl

instance : AdSmooth (Sect X) where
  smooth s := s.smooth.mono fun _ h => Sect.ext h

lemma locally (s : Sect X) (g : GA) : ∀ᶠ a in 𝓝 g, s a = s g := by
  filter_upwards [AdSmooth.eventually s g] with a h
  simpa using DFunLike.congr_fun h 1

lemma fixed_iff (s : Sect X) (L : Level) :
    Fixed L s ↔ ∀ u ∈ L.ga, ∀ g, s (g * u) = s g :=
  ⟨fun h _ hu g => DFunLike.congr_fun (h.eq hu) g,
    fun h => Fixed.of_eq fun u hu => Sect.ext (h u hu)⟩

def map (f : X → Y) (h : ∀ (γ : QG) x, f (γ • x) = γ • f x)
    (s : Sect X) : Sect Y where
  toFun g := f (s g)
  equivariance _ _ := by rw [equiv,h]
  smooth := s.smooth.mono fun _ e g => congrArg _ (e g)

@[simp] lemma map_apply (f : X → Y) (h) (s : Sect X) (g) :
    map f h s g = f (s g) := rfl

lemma map_shift (f : X → Y) (h) (a : GA) (s : Sect X) :
    map f h (a • s) = a • map f h s := rfl

def map₂ (f : X → X → X)
    (h : ∀ (γ : QG) x y, f (γ • x) (γ • y) = γ • f x y)
    (s t : Sect X) : Sect X where
  toFun g := f (s g) (t g)
  equivariance _ _ := by rw [equiv,equiv,h]
  smooth := (s.smooth.and t.smooth).mono fun _ e g =>
    congrArg₂ _ (e.1 g) (e.2 g)

end

variable {X Y : Type*} [AddCommGroup X] [DistribMulAction QG X]
  [AddCommGroup Y] [DistribMulAction QG Y]

instance : Zero (Sect X) :=
  ⟨⟨fun _ => 0, by simp, by simp⟩⟩

instance : Add (Sect X) := ⟨map₂ (· + ·) (by simp)⟩
instance : Neg (Sect X) := ⟨map (- ·) (by simp)⟩
instance : Sub (Sect X) := ⟨map₂ (· - ·) (by simp [smul_sub])⟩

instance {R : Type*} [Semiring R] [Module R X] [SMulCommClass QG R X] :
    SMul R (Sect X) :=
  ⟨fun r => map (r • ·) (fun _ _ => (smul_comm _ r _).symm)⟩

instance : AddCommGroup (Sect X) :=
  Function.Injective.addCommGroup (fun s : Sect X => ⇑s) DFunLike.coe_injective
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : DistribMulAction GA (Sect X) where
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

@[simp] lemma zero_apply (g : GA) : (0 : Sect X) g = 0 := rfl
@[simp] lemma add_apply (s t : Sect X) (g) : (s+t) g = s g + t g := rfl
@[simp] lemma neg_apply (s : Sect X) (g) : (-s) g = -s g := rfl
@[simp] lemma sub_apply (s t : Sect X) (g) : (s-t) g = s g - t g := rfl

def eval (g : GA) : Sect X →+ X where
  toFun s := s g
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → Sect X) (g : GA) :
    (∑ i ∈ s, f i) g = ∑ i ∈ s, f i g :=
  map_sum (eval g) f s

variable (R : Type*) [Semiring R] [Module R X] [SMulCommClass QG R X]

instance : Module R (Sect X) where
  one_smul _ := Sect.ext fun _ => one_smul R _
  mul_smul _ _ _ := Sect.ext fun _ => mul_smul ..
  smul_zero _ := Sect.ext fun _ => smul_zero _
  smul_add _ _ _ := Sect.ext fun _ => smul_add ..
  add_smul _ _ _ := Sect.ext fun _ => add_smul ..
  zero_smul _ := Sect.ext fun _ => zero_smul R _

instance : SMulCommClass GA R (Sect X) where
  smul_comm _ _ _ := rfl

def evalL (g : GA) : Sect X →ₗ[R] X where
  toFun s := s g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma evalL_apply (g : GA) (s : Sect X) : evalL R g s = s g := rfl

variable {R}

@[simp] lemma smul_apply (r : R) (s : Sect X) (g) :
    (r • s) g = r • s g := rfl

variable [Module R Y] [SMulCommClass QG R Y]

def mapL (f : X →ₗ[R] Y) (h : ∀ (γ : QG) x, f (γ • x) = γ • f x) :
    Sect X →ₗ[R] Sect Y where
  toFun := map f h
  map_add' _ _ := Sect.ext fun _ => map_add f _ _
  map_smul' _ _ := Sect.ext fun _ => map_smul f _ _

@[simp] lemma mapL_apply (f : X →ₗ[R] Y) (h) (s : Sect X) (g) :
    mapL f h s g = f (s g) := rfl

lemma mapL_shift (f : X →ₗ[R] Y) (h) (a : GA) (s : Sect X) :
    mapL f h (a • s) = a • mapL f h s := rfl

end Sect

end OAI.NumberTheory.RankCircuits.XL.Auto
