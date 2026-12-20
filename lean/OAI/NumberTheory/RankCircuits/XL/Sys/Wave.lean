module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Module.LinearMap.End

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Module

structure Wave (R L M : Type) [CommRing R] [Field L] [Algebra R L]
    [AddCommGroup M] [Module R M] where
  out : L →ₗ[R] M

namespace Wave

variable {R L M N : Type} [CommRing R] [Field L] [Algebra R L]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

instance : FunLike (Wave R L M) L M where
  coe w := w.out
  coe_injective _ _ h := by cases ‹Wave R L M›; cases ‹Wave R L M›; exact congrArg _ (DFunLike.coe_injective h)

@[ext] lemma ext {x y : Wave R L M} (h : ∀ b, x b = y b) : x = y :=
  DFunLike.ext _ _ h

instance : LinearMapClass (Wave R L M) R L M where
  map_add f := map_add f.out
  map_smulₛₗ f := map_smul f.out

@[simp] lemma out_apply (x : Wave R L M) (b) : x.out b = x b := rfl
@[simp] lemma mk_apply (l : L →ₗ[R] M) (b) : (Wave.mk l) b = l b := rfl

lemma out_injective : Function.Injective (@out R L M _ _ _ _ _) := by
  rintro ⟨x⟩ ⟨y⟩ h
  exact congrArg _ h

instance : Zero (Wave R L M) := ⟨⟨0⟩⟩
instance : Add (Wave R L M) := ⟨fun x y => ⟨x.out + y.out⟩⟩
instance : Neg (Wave R L M) := ⟨fun x => ⟨-x.out⟩⟩
instance : Sub (Wave R L M) := ⟨fun x y => ⟨x.out - y.out⟩⟩
instance : SMul ℕ (Wave R L M) := ⟨fun r x => ⟨r • x.out⟩⟩
instance : SMul ℤ (Wave R L M) := ⟨fun r x => ⟨r • x.out⟩⟩

instance : AddCommGroup (Wave R L M) :=
  Function.Injective.addCommGroup out out_injective rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : SMul L (Wave R L M) :=
  ⟨fun a x => ⟨x.out.comp (LinearMap.mulLeft R a)⟩⟩

@[simp] lemma zero_apply (b : L) : (0 : Wave R L M) b = 0 := rfl
@[simp] lemma add_apply (x y : Wave R L M) (b) : (x+y) b = x b + y b := rfl
@[simp] lemma neg_apply (x : Wave R L M) (b) : (-x) b = -x b := rfl
@[simp] lemma sub_apply (x y : Wave R L M) (b) : (x-y) b = x b - y b := rfl
@[simp] lemma nsmul_apply (n : ℕ) (x : Wave R L M) (b) : (n • x) b = n • x b := rfl
@[simp] lemma zsmul_apply (n : ℤ) (x : Wave R L M) (b) : (n • x) b = n • x b := rfl
@[simp] lemma smul_apply (a : L) (x : Wave R L M) (b) : (a • x) b = x (a*b) := rfl

instance : Module L (Wave R L M) where
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  one_smul _ := ext fun _ => by simp
  mul_smul _ _ _ := ext fun _ => by simp [mul_assoc, mul_left_comm]
  zero_smul _ := ext fun _ => by simp
  add_smul _ _ _ := ext fun _ => by simp [add_mul]

/-- Apply the wave at a parameter. -/
def read (b : L) : Wave R L M →+ M where
  toFun x := x b
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma read_apply (b : L) (x : Wave R L M) : read b x = x b := rfl

@[simp] lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → Wave R L M) (b : L) :
    (∑ i ∈ s, f i) b = ∑ i ∈ s, f i b :=
  map_sum (read b) f s

/-- For R-scalars we intentionally multiply in the target. Not a general instance
(to avoid two instances for L=R); enabled separately when appropriate. -/
@[implicit_reducible]
def deck : Module R (Wave R L M) :=
  letI : SMul R (Wave R L M) := ⟨fun r x => ⟨r • x.out⟩⟩
  Function.Injective.module R (⟨⟨out, rfl⟩, fun _ _ => rfl⟩ : Wave R L M →+ (L →ₗ[R] M)) out_injective (fun _ _ => rfl)

attribute [local instance] deck

@[simp] lemma deck_apply (r : R) (x : Wave R L M) (b) : (r • x) b = r • x b := rfl

lemma tower : IsScalarTower R L (Wave R L M) := by
  constructor
  intro r a x
  ext b
  simp [map_smul]

attribute [local instance] tower

lemma deck_comm : SMulCommClass L R (Wave R L M) := ⟨fun _ _ _ => rfl⟩
lemma deck_comm' : SMulCommClass R L (Wave R L M) := ⟨fun _ _ _ => rfl⟩

attribute [local instance] deck_comm deck_comm'

variable (L)

/-- Push forward a wave along a module map. -/
def send : (M →ₗ[R] N) →ₗ[R] (Wave R L M →ₗ[L] Wave R L N) where
  toFun f := {
    toFun := fun x => ⟨f.comp x.out⟩
    map_add' := fun _ _ => ext fun _ => map_add f _ _
    map_smul' := fun _ _ => rfl
  }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `send` on endomorphisms. -/
def act : End R M →+* End L (Wave R L M) where
  __ := (send L).toAddMonoidHom
  map_one' := rfl
  map_mul' _ _ := rfl

variable {L}

@[simp] lemma send_apply (f : M →ₗ[R] N) (x : Wave R L M) (b) :
    send L f x b = f (x b) := rfl

@[simp] lemma act_apply (f : End R M) (x : Wave R L M) (b) :
    act L f x b = f (x b) := rfl

/-- Wave taking values in a submodule. -/
def over (L : Type) [Field L] [Algebra R L] (S : Submodule R M) :
    Submodule L (Wave R L M) where
  carrier := {x | ∀ b, x b ∈ S}
  zero_mem' _ := S.zero_mem
  add_mem' h k _ := S.add_mem (h _) (k _)
  smul_mem' _ _ h _ := h _

@[simp] lemma mem_over {S : Submodule R M} {x : Wave R L M} :
    x ∈ over L S ↔ ∀ b, x b ∈ S := Iff.rfl

lemma over_mono {S T : Submodule R M} (h : S ≤ T) : over L S ≤ over L T :=
  fun _ hx b => h (hx b)

lemma send_over {S : Submodule R M} {T : Submodule R N} {f : M →ₗ[R] N}
    (hf : ∀ v ∈ S, f v ∈ T) {x : Wave R L M} (hx : x ∈ over L S) :
    send L f x ∈ over L T := fun _ => hf _ (hx _)

lemma act_over {S : Submodule R M} {f : End R M} (hf : ∀ v ∈ S, f v ∈ S)
    {x : Wave R L M} (hx : x ∈ over L S) : act L f x ∈ over L S :=
  send_over hf hx

def restr {S : Submodule R M} (x : Wave R L M) (hx : x ∈ over L S) : Wave R L S :=
  ⟨x.out.codRestrict S hx⟩

@[simp] lemma restr_apply {S : Submodule R M} (x : Wave R L M) hx (b) :
    (restr (S := S) x hx b : M) = x b := rfl

end Wave
