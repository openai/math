module

public import OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate.FirstCohomology
public import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Tactic.Abel

/-!
# Continuous second cohomology

Like Defs. Standard cocycles modulo coboundaries.
-/

@[expose] public noncomputable section

open Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {M N : Type*} [AddCommGroup M] [AddCommGroup N] [TopologicalSpace M] [TopologicalSpace N]

/-- Continuous 2-cocycles. -/
structure Z2 (ρ : Action G M) where
  toFun : G → G → M
  cont : Continuous (uncurry toFun)
  coc : ∀ g h i, ρ g (toFun h i) + toFun g (h * i) = toFun (g * h) i + toFun g h

namespace Z2
variable {ρ : Action G M}

instance : CoeFun (Z2 ρ) (fun _ => G → G → M) := ⟨toFun⟩

@[ext] lemma ext {x y : Z2 ρ} (h : ∀ g h, x g h = y g h) : x = y := by
  cases x; cases y; cases funext (fun g => funext (h g)); rfl

@[fun_prop] lemma continuous (x : Z2 ρ) {X : Type*} [TopologicalSpace X]
    {a b : X → G} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun t => x (a t) (b t)) := x.cont.comp (ha.prodMk hb)

lemma toFun_injective : Injective (toFun (ρ := ρ)) := fun _ _ h =>
  ext fun g => congr_fun (congr_fun h g)

instance : Zero (Z2 ρ) := ⟨⟨0, continuous_const, by simp⟩⟩

section
variable {R : Type*} [Semiring R] [Module R M]
variable [ContinuousConstSMul R M] [ρ.Linear R]

instance : SMul R (Z2 ρ) := ⟨fun r x =>
  ⟨fun g h => r • x g h, x.cont.const_smul _, by simp [ρ.map_smul, ← smul_add, x.coc]⟩⟩

@[simp] lemma smul_apply (r : R) (x : Z2 ρ) (g h : G) : (r • x) g h = r • x g h := rfl
end

@[simp] lemma zero_apply (g h : G) : (0 : Z2 ρ) g h = 0 := rfl

variable [IsTopologicalAddGroup M]

instance : Add (Z2 ρ) := ⟨fun x y =>
  ⟨fun g h => x g h + y g h, x.cont.add y.cont, by
    intros; rw [map_add, add_add_add_comm, x.coc, y.coc, add_add_add_comm]⟩⟩
instance : Sub (Z2 ρ) := ⟨fun x y =>
  ⟨fun g h => x g h - y g h, x.cont.sub y.cont, by
    intros; rw [map_sub, sub_add_sub_comm, x.coc, y.coc, sub_add_sub_comm]⟩⟩
instance : Neg (Z2 ρ) := ⟨fun x =>
  ⟨fun g h => - x g h, x.cont.neg, by intros; rw [map_neg, ← neg_add, x.coc, neg_add]⟩⟩

instance : AddCommGroup (Z2 ρ) :=
  toFun_injective.addCommGroup toFun rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance {R : Type*} [Semiring R] [Module R M] [ContinuousConstSMul R M]
    [ρ.Linear R] : Module R (Z2 ρ) :=
  toFun_injective.module R ⟨⟨toFun, rfl⟩, fun _ _ => rfl⟩ (fun _ _ => rfl)

@[simp] lemma add_apply (x y : Z2 ρ) (g h : G) : (x + y) g h = x g h + y g h := rfl
@[simp] lemma sub_apply (x y : Z2 ρ) (g h : G) : (x - y) g h = x g h - y g h := rfl
@[simp] lemma neg_apply (x : Z2 ρ) (g h : G) : (-x) g h = - x g h := rfl
end Z2

variable [IsTopologicalAddGroup M] [IsTopologicalAddGroup N]

variable [ContinuousMul G] [ContinuousMul H] (ρ : Action G M)

def Action.d2 : C(G,M) →+ Z2 ρ where
  toFun x := ⟨fun g h => ρ g (x h) - x (g*h) + x g,
    by unfold uncurry; fun_prop, by intros; simp [ρ.mul, mul_assoc]; abel⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; simp; abel

@[simp] lemma Action.d2_apply (x : C(G, M)) (g h : G) :
    (ρ.d2 x) g h = ρ g (x h) - x (g*h) + x g := rfl

def Action.d2L (R : Type*) [Semiring R] [Module R M] [ContinuousConstSMul R M]
    [ρ.Linear R] : C(G, M) →ₗ[R] Z2 ρ where
  __ := ρ.d2
  map_smul' r x := by ext; simp [ρ.map_smul, smul_sub, smul_add]

@[simp] lemma Action.d2L_apply {R : Type*} [Semiring R] [Module R M]
    [ContinuousConstSMul R M] [ρ.Linear R] (x : C(G, M)) :
    ρ.d2L R x = ρ.d2 x := rfl

/-- Second continuous Galois/group cohomology (cocycles modulo coboundaries). -/
def H2 := Z2 ρ ⧸ ρ.d2.range

instance : AddCommGroup (H2 ρ) := inferInstanceAs (AddCommGroup (_ ⧸ _))

def H2.mk : Z2 ρ →+ H2 ρ := QuotientAddGroup.mk' _

lemma H2.surjective : Surjective (H2.mk ρ) := QuotientAddGroup.mk'_surjective _

variable {ρ}

def Z2.cls (x : Z2 ρ) : H2 ρ := H2.mk ρ x

lemma Z2.cls_eq_zero (x : Z2 ρ) :
    x.cls = 0 ↔ ∃ y, ρ.d2 y = x :=
  QuotientAddGroup.eq_zero_iff _

@[simp] lemma Z2.cls_d (y : C(G, M)) : (ρ.d2 y).cls = 0 := (cls_eq_zero _).mpr ⟨_, rfl⟩

@[simp] lemma H2.mk_apply (x : Z2 ρ) : H2.mk ρ x = x.cls := rfl

@[elab_as_elim] lemma H2.induction {P : H2 ρ → Prop} (x : H2 ρ)
    (cls : ∀ y : Z2 ρ, P y.cls) : P x := by
  obtain ⟨_, rfl⟩ := H2.surjective ρ x
  exact cls _

def H2.lift {A : Type*} [AddCommGroup A] (f : Z2 ρ →+ A) (hf : ∀ x, f (ρ.d2 x) = 0) :
    H2 ρ →+ A :=
  QuotientAddGroup.lift _ f (by rintro _ ⟨x, rfl⟩; exact hf _)

@[simp] lemma H2.lift_cls {A : Type*} [AddCommGroup A] (f : Z2 ρ →+ A)
    (hf : ∀ x, f (ρ.d2 x) = 0) (y : Z2 ρ) : H2.lift f hf y.cls = f y := rfl

namespace Z2

@[simp] lemma cls_zero : (0 : Z2 ρ).cls = 0 := map_zero (H2.mk _)
@[simp] lemma cls_add (x y : Z2 ρ) : (x + y).cls = x.cls + y.cls := map_add (H2.mk _) _ _
@[simp] lemma cls_sub (x y : Z2 ρ) : (x - y).cls = x.cls - y.cls := map_sub (H2.mk _) _ _
@[simp] lemma cls_neg (x : Z2 ρ) : (-x).cls = -x.cls := map_neg (H2.mk _) _

end Z2

section
variable (ρ) (R : Type*) [Semiring R] [Module R M] [ContinuousConstSMul R M] [ρ.Linear R]

/- For modules over semirings, quotient may want module over ring. -/
instance : SMul R (H2 ρ) where
  smul r := H2.lift ((H2.mk ρ).comp (DistribSMul.toAddMonoidHom _ r)) <| by
    intro x
    change (r • ρ.d2 x).cls = 0
    rw [Z2.cls_eq_zero]
    exact ⟨r • x, (ρ.d2L R).map_smul r x⟩

@[simp] lemma Z2.cls_smul (r : R) (x : Z2 ρ) :
    (r • x).cls = r • x.cls := rfl

instance : Module R (H2 ρ) :=
  (H2.surjective ρ).module R (H2.mk ρ) (fun _ _ => rfl)

def H2.mkL : Z2 ρ →ₗ[R] H2 ρ where
  __ := H2.mk ρ
  map_smul' _ _ := rfl

@[simp] lemma H2.mkL_apply (x : Z2 ρ) : H2.mkL ρ R x = x.cls := rfl

end

section Towers
variable {R S : Type*} [Semiring R] [Semiring S] [Module R M] [Module S M]
  [ContinuousConstSMul R M] [ContinuousConstSMul S M]
  [ρ.Linear R] [ρ.Linear S] [SMul R S] [IsScalarTower R S M]

omit [ContinuousMul G] [IsTopologicalAddGroup M] in
instance : IsScalarTower R S (Z2 ρ) :=
  ⟨fun r s _ => Z2.ext fun _ _ => smul_assoc r s _⟩

instance : IsScalarTower R S (H2 ρ) where
  smul_assoc r s x := by
    induction x using H2.induction
    simp only [← Z2.cls_smul, smul_assoc]

end Towers

/-! ## Cochain API -/

section
omit [ContinuousMul G] [ContinuousMul H]

def Z1.toC : Z1 ρ →+ C(G, M) where
  toFun x := ⟨_, x.cont⟩
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma Z1.toC_apply (x : Z1 ρ) (g : G) :
    Z1.toC x g = x g := rfl

lemma Z1.toC_injective : Injective (Z1.toC (ρ := ρ)) :=
  fun _ _ h => Z1.ext (DFunLike.congr_fun h)

variable (M)

def preC (f : H →* G) (hf : Continuous f) : C(G, M) →+ C(H, M) where
  toFun x := x.comp ⟨_, hf⟩
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma preC_apply (f : H →* G) (hf : Continuous f) (x : C(G, M)) (g : H) :
    preC M f hf x g = x (f g) := rfl

@[simp] lemma preC_toC (f : H →* G) (hf : Continuous f) (x : Z1 ρ) :
    preC M f hf x.toC = (Z1.comp ρ f hf x).toC := rfl

variable {M} {σ : Action G N} (f : Arrow ρ σ)

def Arrow.c1 : C(G, M) →+ C(G, N) where
  toFun x := ⟨_, f.continuous.comp x.continuous⟩
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

@[simp] lemma Arrow.c1_apply (x : C(G, M)) (g : G) : f.c1 x g = f (x g) := rfl

@[simp] lemma Arrow.c1_toC (x : Z1 ρ) :
    f.c1 x.toC = (f.z1 x).toC := rfl

end

@[simp] lemma Z1.d2_toC (x : Z1 ρ) : ρ.d2 x.toC = 0 := by
  ext; simp [x.mul]

lemma Action.d2_eq_zero (ρ : Action G M) (x : C(G, M)) :
    ρ.d2 x = 0 ↔ ∃ z : Z1 ρ, z.toC = x := by
  constructor
  · intro h
    refine ⟨⟨_, x.continuous, fun g i => ?_⟩, rfl⟩
    symm
    rw [← sub_eq_zero, ← sub_add_eq_add_sub, ← Action.d2_apply, h, Z2.zero_apply]
  · rintro ⟨_, rfl⟩; simp

/-! ## Functoriality -/

section Restriction
variable (ρ) (f : H →* G) (hf : Continuous f)

def Z2.comp : Z2 ρ →+ Z2 (ρ.comp f hf) where
  toFun x := ⟨fun g h => x (f g) (f h),
    x.cont.comp (hf.prodMap hf), by simp [x.coc]⟩
  map_zero' := rfl
  map_add' _ _ := rfl

omit [ContinuousMul G] [ContinuousMul H] in
@[simp] lemma Z2.comp_apply (x : Z2 ρ) (g h : H) :
    (Z2.comp ρ f hf x) g h = x (f g) (f h) := rfl

@[simp] lemma Z2.comp_d (x : C(G, M)) :
    Z2.comp ρ f hf (ρ.d2 x) = (ρ.comp f hf).d2 (preC M f hf x) := by
  ext; simp

def H2.comp : H2 ρ →+ H2 (ρ.comp f hf) :=
  H2.lift ((H2.mk _).comp (Z2.comp _ _ _)) (by simp)

@[simp] lemma H2.comp_cls (x : Z2 ρ) :
    H2.comp ρ f hf x.cls = (Z2.comp ρ f hf x).cls := rfl

variable (R : Type*) [Semiring R] [Module R M] [ContinuousConstSMul R M] [ρ.Linear R]

def Z2.compL : Z2 ρ →ₗ[R] Z2 (ρ.comp f hf) where
  __ := Z2.comp ρ f hf
  map_smul' _ _ := rfl

def H2.compL : H2 ρ →ₗ[R] H2 (ρ.comp f hf) where
  __ := H2.comp ρ f hf
  map_smul' r x := by induction x using H2.induction; rfl

omit [ContinuousMul G] [ContinuousMul H] in
@[simp] lemma Z2.compL_apply (x : Z2 ρ) :
    Z2.compL ρ f hf R x = Z2.comp ρ f hf x := rfl

@[simp] lemma H2.compL_apply (x : H2 ρ) :
    H2.compL ρ f hf R x = H2.comp ρ f hf x := rfl

end Restriction

namespace Arrow
variable {σ : Action G N} (f : Arrow ρ σ)

def z2 : Z2 ρ →+ Z2 σ where
  toFun x := ⟨fun g h => f (x g h), f.continuous.comp x.cont, by
    intros; rw [← f.act, ← map_add, x.coc, map_add]⟩
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

omit [ContinuousMul G] in
@[simp] lemma z2_apply (x : Z2 ρ) (g h : G) : (f.z2 x) g h = f (x g h) := rfl

@[simp] lemma z2_d (x : C(G, M)) : f.z2 (ρ.d2 x) = σ.d2 (f.c1 x) := by
  ext; simp [f.act]

def h2 : H2 ρ →+ H2 σ := H2.lift ((H2.mk _).comp f.z2) (by simp)

@[simp] lemma h2_cls (x : Z2 ρ) : f.h2 x.cls = (f.z2 x).cls := rfl

section
variable (R : Type*) [Semiring R] [Module R M] [Module R N]
  [ContinuousConstSMul R M] [ContinuousConstSMul R N]
  [ρ.Linear R] [σ.Linear R]
  (hf : ∀ (r : R) x, f (r • x) = r • f x)

def z2L (hf : ∀ (r : R) x, f (r • x) = r • f x) : Z2 ρ →ₗ[R] Z2 σ where
  __ := f.z2
  map_smul' _ _ := Z2.ext fun _ _ => hf _ _

def h2L (hf : ∀ (r : R) x, f (r • x) = r • f x) : H2 ρ →ₗ[R] H2 σ where
  __ := f.h2
  map_smul' r x := by
    induction x using H2.induction with
    | cls x => exact congrArg Z2.cls ((f.z2L R hf).map_smul r x)

omit [ContinuousMul G] in
@[simp] lemma z2L_apply (x : Z2 ρ) : f.z2L R hf x = f.z2 x := rfl

@[simp] lemma h2L_apply (x : H2 ρ) : f.h2L R hf x = f.h2 x := rfl

end

end Arrow

end OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate
