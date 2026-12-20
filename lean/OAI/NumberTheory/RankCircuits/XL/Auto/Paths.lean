module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Line

/-!
# Additive path functions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


/-- Additive path functions on the rational projective line. -/
structure Paths (W : Type*) [AddCommGroup W] where
  toFun : P → P → W
  chain : ∀ x y z, toFun x y + toFun y z = toFun x z

namespace Paths

variable {W V : Type*} [AddCommGroup W] [AddCommGroup V]

instance : FunLike (Paths W) P (P → W) where
  coe := toFun
  coe_injective := by
    rintro ⟨⟩ ⟨⟩ h
    cases h; rfl

@[simp] lemma toFun_eq_coe (f : Paths W) : f.toFun = f := rfl

@[simp] lemma mk_apply (f : P → P → W) (h) (x y) :
    (⟨f,h⟩ : Paths W) x y = f x y := rfl

@[ext] lemma ext {f g : Paths W} (h : ∀ x y, f x y = g x y) : f = g :=
  DFunLike.ext _ _ fun x => funext (h x)

variable (f g : Paths W) (x y z : P)

lemma join : f x y + f y z = f x z := f.chain x y z

@[simp] lemma self : f x x = 0 := by simpa using f.join x x x

lemma flip : f y x = - f x y := neg_eq_of_add_eq_zero_right (by rw [join,self]) |>.symm


lemma diff : f x z - f x y = f y z := by rw [← f.join x y z]; abel

/-- Path function as a difference. -/
def of (p : P → W) : Paths W where
  toFun x y := p y - p x
  chain _ _ _ := by abel

@[simp] lemma of_apply (p : P → W) (x y) :
    of p x y = p y - p x := rfl

instance : Zero (Paths W) :=
  ⟨⟨fun _ _ => 0, by simp⟩⟩

instance : Add (Paths W) :=
  ⟨fun f g => ⟨fun x y => f x y + g x y, fun x y z => by
    rw [add_add_add_comm, f.join, g.join]⟩⟩

instance : Neg (Paths W) :=
  ⟨fun f => ⟨fun x y => -f x y, fun x y z => by rw [← f.join x y z]; abel⟩⟩

instance : Sub (Paths W) :=
  ⟨fun f g => ⟨fun x y => f x y - g x y, fun x y z => by
    rw [← f.join x y z, ← g.join x y z]; abel⟩⟩

instance {R : Type*} [Semiring R] [Module R W] : SMul R (Paths W) :=
  ⟨fun r f => ⟨fun x y => r • f x y, fun _ _ _ => by rw [← smul_add, f.join]⟩⟩

instance : AddCommGroup (Paths W) :=
  Function.Injective.addCommGroup (fun f : Paths W => ⇑f) DFunLike.coe_injective
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] lemma zero_apply : (0 : Paths W) x y = 0 := rfl
@[simp] lemma add_apply : (f+g) x y = f x y + g x y := rfl
@[simp] lemma neg_apply : (-f) x y = -f x y := rfl
@[simp] lemma sub_apply : (f-g) x y = f x y - g x y := rfl

def eval : Paths W →+ W where
  toFun f := f x y
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → Paths W) :
    (∑ i ∈ s, f i) x y = ∑ i ∈ s, f i x y :=
  map_sum (eval x y) f s

instance : SMul QG (Paths W) :=
  ⟨fun γ f => ⟨fun x y => f (γ⁻¹ • x) (γ⁻¹ • y), fun _ _ _ => f.join ..⟩⟩

lemma shift_apply (γ : QG) : (γ • f) x y = f (γ⁻¹ • x) (γ⁻¹ • y) := rfl

instance : DistribMulAction QG (Paths W) where
  one_smul _ := Paths.ext (by simp [shift_apply])
  mul_smul _ _ _ := Paths.ext (by simp [shift_apply, mul_smul])
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

@[simp] lemma shift_smul (γ : QG) : (γ • f) (γ • x) (γ • y) = f x y := by
  simp [shift_apply]

def map (u : W →+ V) : Paths W →+ Paths V where
  toFun f := ⟨fun x y => u (f x y), fun _ _ _ => by rw [← map_add, join]⟩
  map_zero' := Paths.ext fun _ _ => map_zero u
  map_add' _ _ := Paths.ext fun _ _ => map_add u _ _

@[simp] lemma map_apply (u : W →+ V) : map u f x y = u (f x y) := rfl

variable {R : Type*} [Semiring R] [Module R W] [Module R V]

def toFunAdd : Paths W →+ (P → P → W) where
  toFun f := f
  map_zero' := rfl
  map_add' _ _ := rfl

instance : Module R (Paths W) :=
  Function.Injective.module R toFunAdd DFunLike.coe_injective (fun _ _ => rfl)

instance : SMulCommClass QG R (Paths W) where
  smul_comm _ _ _ := rfl

@[simp] lemma smul_apply (r : R) : (r • f) x y = r • f x y := rfl

def mapL (u : W →ₗ[R] V) : Paths W →ₗ[R] Paths V where
  toFun := map u.toAddMonoidHom
  map_add' := map_add _
  map_smul' _ _ := Paths.ext fun _ _ => map_smul u _ _

@[simp] lemma mapL_apply (u : W →ₗ[R] V) : mapL u f x y = u (f x y) := rfl

end Paths

end OAI.NumberTheory.RankCircuits.XL.Auto
