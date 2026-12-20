module

public import Mathlib.Topology.Algebra.Group.ZPow
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel


@[expose] public noncomputable section

open Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate

/-- Additive representation with continuous action. Can use extra
scalars (see `Action.Linear`) but base definition doesn't depend on them. -/
@[ext]
structure Action (G M : Type*) [Group G] [TopologicalSpace G]
    [AddCommGroup M] [TopologicalSpace M] where
  act : G → M →+ M
  one : ∀ x, act 1 x = x
  mul : ∀ g h x, act (g * h) x = act g (act h x)
  cont : Continuous fun x : G × M => act x.1 x.2

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {M N : Type*} [AddCommGroup M] [AddCommGroup N] [TopologicalSpace M] [TopologicalSpace N]

namespace Action
variable (ρ : Action G M)

instance : CoeFun (Action G M) (fun _ => G → M →+ M) := ⟨act⟩

attribute [simp] one

@[fun_prop] lemma continuous_act {X : Type*} [TopologicalSpace X]
    {g : X → G} {x : X → M} (hg : Continuous g) (hx : Continuous x) :
    Continuous (fun y => ρ (g y) (x y)) := ρ.cont.comp (hg.prodMk hx)

class Linear (R : Type*) [Semiring R] [Module R M] : Prop where
  smul : ∀ g (r : R) x, ρ g (r • x) = r • ρ g x

instance : ρ.Linear ℤ := ⟨fun _ _ _ => map_zsmul ..⟩
instance : ρ.Linear ℕ := ⟨fun _ _ _ => map_nsmul ..⟩

lemma map_smul {R : Type*} [Semiring R] [Module R M] [ρ.Linear R] (g : G) (r : R) (x : M) :
    ρ g (r • x) = r • ρ g x := Linear.smul ..

def repr (R : Type*) [Semiring R] [Module R M] [ρ.Linear R] :
    G →* (M →ₗ[R] M) where
  toFun g := {ρ g with map_smul' := ρ.map_smul g}
  map_one' := LinearMap.ext ρ.one
  map_mul' g h := LinearMap.ext (ρ.mul g h)

def comp (f : H →* G) (hf : Continuous f) : Action H M where
  act g := ρ (f g)
  one := by simp
  mul := by simp [ρ.mul]
  cont := ρ.continuous_act (hf.comp continuous_fst) continuous_snd

@[simp] lemma comp_apply (f : H →* G) (hf : Continuous f) (g : H) :
    (ρ.comp f hf) g = ρ (f g) := rfl

instance {R : Type*} [Semiring R] [Module R M] [ρ.Linear R]
    (f : H →* G) (hf : Continuous f) : (ρ.comp f hf).Linear R :=
  ⟨fun g => ρ.map_smul (f g)⟩

abbrev res (U : Subgroup G) : Action U M := ρ.comp U.subtype continuous_subtype_val

end Action

/-- Continuous 1-cocycles. -/
structure Z1 (ρ : Action G M) where
  toFun : G → M
  cont : Continuous toFun
  mul : ∀ g h, toFun (g * h) = ρ g (toFun h) + toFun g

namespace Z1
variable {ρ : Action G M}

instance : CoeFun (Z1 ρ) (fun _ => G → M) := ⟨toFun⟩

@[ext] lemma ext {x y : Z1 ρ} (h : ∀ g, x g = y g) : x = y := by
  cases x; cases y; cases funext h; rfl

attribute [fun_prop] cont

@[simp] lemma apply_one (x : Z1 ρ) : x 1 = 0 := by simpa using (x.mul 1 1)

lemma toFun_injective : Injective (toFun (ρ := ρ)) := fun _ _ h => ext (congr_fun h)

instance : Zero (Z1 ρ) := ⟨⟨0, continuous_const, by simp⟩⟩

section
variable {R : Type*} [Semiring R] [Module R M]
variable [ContinuousConstSMul R M] [ρ.Linear R]

instance : SMul R (Z1 ρ) := ⟨fun r x =>
  ⟨fun g => r • x g, x.cont.const_smul _, by simp [x.mul, smul_add, ρ.map_smul]⟩⟩

@[simp] lemma smul_apply (r : R) (x : Z1 ρ) (g : G) : (r • x) g = r • x g := rfl
end

@[simp] lemma zero_apply (g : G) : (0 : Z1 ρ) g = 0 := rfl

variable [IsTopologicalAddGroup M]

instance : Add (Z1 ρ) := ⟨fun x y =>
  ⟨fun g => x g + y g, x.cont.add y.cont, by intros; simp [x.mul, y.mul]; abel⟩⟩
instance : Sub (Z1 ρ) := ⟨fun x y =>
  ⟨fun g => x g - y g, x.cont.sub y.cont, by intros; simp [x.mul, y.mul]; abel⟩⟩
instance : Neg (Z1 ρ) := ⟨fun x =>
  ⟨fun g => - x g, x.cont.neg, by intros; simp [x.mul]; abel⟩⟩

instance : AddCommGroup (Z1 ρ) :=
  toFun_injective.addCommGroup toFun rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance {R : Type*} [Semiring R] [Module R M] [ContinuousConstSMul R M]
    [ρ.Linear R] : Module R (Z1 ρ) :=
  toFun_injective.module R ⟨⟨toFun, rfl⟩, fun _ _ => rfl⟩ (fun _ _ => rfl)

@[simp] lemma add_apply (x y : Z1 ρ) (g : G) : (x + y) g = x g + y g := rfl
@[simp] lemma sub_apply (x y : Z1 ρ) (g : G) : (x - y) g = x g - y g := rfl
@[simp] lemma neg_apply (x : Z1 ρ) (g : G) : (-x) g = - x g := rfl
end Z1

variable [IsTopologicalAddGroup M] [IsTopologicalAddGroup N]
variable (ρ : Action G M)

def Action.d : M →+ Z1 ρ where
  toFun x := ⟨fun g => ρ g x - x, by fun_prop, by simp [ρ.mul]⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; simp; abel

@[simp] lemma Action.d_apply (x : M) (g : G) :
    (ρ.d x) g = ρ g x - x := rfl

def Action.dL (R : Type*) [Semiring R] [Module R M] [ContinuousConstSMul R M]
    [ρ.Linear R] : M →ₗ[R] Z1 ρ where
  __ := ρ.d
  map_smul' r x := by ext; simp [ρ.map_smul, smul_sub]

@[simp] lemma Action.dL_apply {R : Type*} [Semiring R] [Module R M]
    [ContinuousConstSMul R M] [ρ.Linear R] (x : M) :
    ρ.dL R x = ρ.d x := rfl

/-- First continuous Galois/group cohomology (cocycles modulo coboundaries). -/
def H1 := Z1 ρ ⧸ ρ.d.range

instance : AddCommGroup (H1 ρ) := inferInstanceAs (AddCommGroup (_ ⧸ _))

def H1.mk : Z1 ρ →+ H1 ρ := QuotientAddGroup.mk' _

lemma H1.surjective : Surjective (H1.mk ρ) := QuotientAddGroup.mk'_surjective _

variable {ρ}

def Z1.cls (x : Z1 ρ) : H1 ρ := H1.mk ρ x

lemma Z1.cls_eq_zero (x : Z1 ρ) :
    x.cls = 0 ↔ ∃ y, ρ.d y = x :=
  QuotientAddGroup.eq_zero_iff _

@[simp] lemma Z1.cls_d (y : M) : (ρ.d y).cls = 0 := (cls_eq_zero _).mpr ⟨_, rfl⟩

@[simp] lemma H1.mk_apply (x : Z1 ρ) : H1.mk ρ x = x.cls := rfl

@[elab_as_elim] lemma H1.induction {P : H1 ρ → Prop} (x : H1 ρ)
    (cls : ∀ y : Z1 ρ, P y.cls) : P x := by
  obtain ⟨_, rfl⟩ := H1.surjective ρ x
  exact cls _

def H1.lift {A : Type*} [AddCommGroup A] (f : Z1 ρ →+ A) (hf : ∀ x, f (ρ.d x) = 0) :
    H1 ρ →+ A :=
  QuotientAddGroup.lift _ f (by rintro _ ⟨x, rfl⟩; exact hf _)

@[simp] lemma H1.lift_cls {A : Type*} [AddCommGroup A] (f : Z1 ρ →+ A)
    (hf : ∀ x, f (ρ.d x) = 0) (y : Z1 ρ) : H1.lift f hf y.cls = f y := rfl

namespace Z1

@[simp] lemma cls_zero : (0 : Z1 ρ).cls = 0 := map_zero (H1.mk _)
@[simp] lemma cls_add (x y : Z1 ρ) : (x + y).cls = x.cls + y.cls := map_add (H1.mk _) _ _
@[simp] lemma cls_sub (x y : Z1 ρ) : (x - y).cls = x.cls - y.cls := map_sub (H1.mk _) _ _
@[simp] lemma cls_neg (x : Z1 ρ) : (-x).cls = -x.cls := map_neg (H1.mk _) _

end Z1

section
variable (ρ) (R : Type*) [Semiring R] [Module R M] [ContinuousConstSMul R M] [ρ.Linear R]

/- For modules over semirings, quotient may want module over ring. -/
instance : SMul R (H1 ρ) where
  smul r := H1.lift ((H1.mk ρ).comp (DistribSMul.toAddMonoidHom _ r)) <| by
    intro x
    change (r • ρ.d x).cls = 0
    rw [Z1.cls_eq_zero]
    exact ⟨r • x, (ρ.dL R).map_smul r x⟩

@[simp] lemma Z1.cls_smul (r : R) (x : Z1 ρ) :
    (r • x).cls = r • x.cls := rfl

instance : Module R (H1 ρ) :=
  (H1.surjective ρ).module R (H1.mk ρ) (fun _ _ => rfl)

def H1.mkL : Z1 ρ →ₗ[R] H1 ρ where
  __ := H1.mk ρ
  map_smul' _ _ := rfl

@[simp] lemma H1.mkL_apply (x : Z1 ρ) : H1.mkL ρ R x = x.cls := rfl

end

section Towers
variable {R S : Type*} [Semiring R] [Semiring S] [Module R M] [Module S M]
  [ContinuousConstSMul R M] [ContinuousConstSMul S M]
  [ρ.Linear R] [ρ.Linear S] [SMul R S] [IsScalarTower R S M]

omit [IsTopologicalAddGroup M] in
instance : IsScalarTower R S (Z1 ρ) :=
  ⟨fun r s _ => Z1.ext fun _ => smul_assoc r s _⟩

instance : IsScalarTower R S (H1 ρ) where
  smul_assoc r s x := by
    induction x using H1.induction
    simp only [← Z1.cls_smul, smul_assoc]

end Towers

/-! ## Functoriality -/

section Restriction
variable (ρ) (f : H →* G) (hf : Continuous f)

def Z1.comp : Z1 ρ →+ Z1 (ρ.comp f hf) where
  toFun x := ⟨_, x.cont.comp hf, by simp [x.mul]⟩
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma Z1.comp_apply (x : Z1 ρ) (g : H) :
    (Z1.comp ρ f hf x) g = x (f g) := rfl

@[simp] lemma Z1.comp_d (x : M) :
    Z1.comp ρ f hf (ρ.d x) = (ρ.comp f hf).d x := rfl

def H1.comp : H1 ρ →+ H1 (ρ.comp f hf) :=
  H1.lift ((H1.mk _).comp (Z1.comp _ _ _)) (by simp)

@[simp] lemma H1.comp_cls (x : Z1 ρ) :
    H1.comp ρ f hf x.cls = (Z1.comp ρ f hf x).cls := rfl

variable (R : Type*) [Semiring R] [Module R M] [ContinuousConstSMul R M] [ρ.Linear R]

def Z1.compL : Z1 ρ →ₗ[R] Z1 (ρ.comp f hf) where
  __ := Z1.comp ρ f hf
  map_smul' _ _ := rfl

def H1.compL : H1 ρ →ₗ[R] H1 (ρ.comp f hf) where
  __ := H1.comp ρ f hf
  map_smul' r x := by induction x using H1.induction; rfl

@[simp] lemma Z1.compL_apply (x : Z1 ρ) :
    Z1.compL ρ f hf R x = Z1.comp ρ f hf x := rfl

@[simp] lemma H1.compL_apply (x : H1 ρ) :
    H1.compL ρ f hf R x = H1.comp ρ f hf x := rfl

end Restriction

@[ext] structure Arrow (ρ : Action G M) (σ : Action G N)
    extends M →+ N where
  cont : Continuous toFun
  comm : ∀ g x, toFun (ρ g x) = σ g (toFun x)

variable {σ : Action G N}

instance : FunLike (Arrow ρ σ) M N where
  coe f := f.toFun
  coe_injective := fun _ _ h => Arrow.ext h

instance : AddMonoidHomClass (Arrow ρ σ) M N where
  map_add f := f.map_add'
  map_zero f := f.map_zero'

namespace Arrow
variable (f : Arrow ρ σ)
omit [IsTopologicalAddGroup M] [IsTopologicalAddGroup N] in
@[fun_prop] lemma continuous : Continuous f := f.cont

omit [IsTopologicalAddGroup M] [IsTopologicalAddGroup N] in
lemma act (g : G) (x : M) : f (ρ g x) = σ g (f x) := f.comm g x

def z1 : Z1 ρ →+ Z1 σ where
  toFun x := ⟨_, f.continuous.comp x.cont, by simp [x.mul, f.act]⟩
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

@[simp] lemma z1_apply (x : Z1 ρ) (g : G) : (f.z1 x) g = f (x g) := rfl

@[simp] lemma z1_d (x : M) : f.z1 (ρ.d x) = σ.d (f x) := by
  ext; simp [f.act]

def h1 : H1 ρ →+ H1 σ := H1.lift ((H1.mk _).comp f.z1) (by simp)

@[simp] lemma h1_cls (x : Z1 ρ) : f.h1 x.cls = (f.z1 x).cls := rfl

section
variable (R : Type*) [Semiring R] [Module R M] [Module R N]
  [ContinuousConstSMul R M] [ContinuousConstSMul R N]
  [ρ.Linear R] [σ.Linear R]
  (hf : ∀ (r : R) x, f (r • x) = r • f x)

def z1L (hf : ∀ (r : R) x, f (r • x) = r • f x) : Z1 ρ →ₗ[R] Z1 σ where
  __ := f.z1
  map_smul' _ _ := Z1.ext fun _ => hf _ _

def h1L (hf : ∀ (r : R) x, f (r • x) = r • f x) : H1 ρ →ₗ[R] H1 σ where
  __ := f.h1
  map_smul' r x := by
    induction x using H1.induction with
    | cls x => exact congrArg Z1.cls ((f.z1L R hf).map_smul r x)

@[simp] lemma z1L_apply (x : Z1 ρ) : f.z1L R hf x = f.z1 x := rfl

@[simp] lemma h1L_apply (x : H1 ρ) : f.h1L R hf x = f.h1 x := rfl

end

end Arrow

end OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate
