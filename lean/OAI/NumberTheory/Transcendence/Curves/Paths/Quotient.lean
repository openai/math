module

public import OAI.NumberTheory.Transcendence.Curves.Paths.PathBasis
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Intrinsic path lattice quotients

We justify the Betti model by finite word matrices. For loops this is a
group algebra modulo a power of its augmentation ideal; for paths it
is a quotient of the free module on path classes. For paths we check
that it does not matter whether we mod out on the right or on the left.
The coordinate presentations send each path to `PathBasis.betti`, so
composition in these presentations is just multiplication.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves

open Series

variable {C : Type*} [TopologicalSpace C] {x y z : C} {α : Type*} {n : ℕ}

/-- Group algebra of loops. -/
abbrev LoopAlgebra (R : Type*) [CommRing R] (x : C) :=
  MonoidAlgebra R (FundamentalGroup C x)

variable {R : Type*} [CommRing R]

namespace LoopAlgebra

/-- Loop as an element of the group algebra. -/
def of (R : Type*) [CommRing R] (x : C) :
    FundamentalGroup C x →* LoopAlgebra R x :=
  MonoidAlgebra.of R _

def augmentation : LoopAlgebra R x →ₐ[R] R :=
  Bialgebra.counitAlgHom R _

@[simp] theorem augmentation_of (p : FundamentalGroup C x) :
    augmentation (of R x p) = 1 := by
  simp [augmentation, of, MonoidAlgebra.of_apply]

theorem alg_ext {S : Type*} [Semiring S] [Algebra R S]
    {f g : LoopAlgebra R x →ₐ[R] S}
    (h : ∀ p, f (of R x p) = g (of R x p)) : f = g := by
  apply (MonoidAlgebra.lift R S _).symm.injective
  exact MonoidHom.ext h

/-- Augmentation ideal. -/
abbrev I (R : Type*) [CommRing R] (x : C) : Ideal (LoopAlgebra R x) :=
  RingHom.ker augmentation

theorem of_sub_mem (p : FundamentalGroup C x) :
    of R x p - 1 ∈ I R x := by
  rw [I, RingHom.mem_ker]; simp

end LoopAlgebra

/-- Intrinsic Betti loop ring. -/
abbrev LoopRing (R : Type*) [CommRing R] (x : C) (n : ℕ) :=
  LoopAlgebra R x ⧸ (LoopAlgebra.I R x ^ (n+1))

namespace LoopRing

def project (n : ℕ) : LoopAlgebra R x →ₐ[R] LoopRing R x n := Ideal.Quotient.mkₐ R _

theorem project_surjective (n : ℕ) :
    Function.Surjective (project n : LoopAlgebra R x → _) :=
  Ideal.Quotient.mkₐ_surjective R _

theorem project_eq_zero (u : LoopAlgebra R x) :
    project n u = 0 ↔ u ∈ LoopAlgebra.I R x ^ (n+1) :=
  Ideal.Quotient.eq_zero_iff_mem

def of (R : Type*) [CommRing R] (x : C) (n : ℕ) :
    FundamentalGroup C x →* LoopRing R x n :=
  (project n).toMonoidHom.comp (LoopAlgebra.of R x)

@[simp] theorem project_of (p : FundamentalGroup C x) :
    project n (LoopAlgebra.of R x p) = of R x n p := rfl

theorem alg_ext {S : Type*} [Semiring S] [Algebra R S]
    {f g : LoopRing R x n →ₐ[R] S}
    (h : ∀ p, f (of R x n p) = g (of R x n p)) : f = g := by
  have he : f.comp (project n) = g.comp (project n) :=
    LoopAlgebra.alg_ext (by simp [h])
  exact AlgHom.ext fun u => by
    obtain ⟨v,rfl⟩ := project_surjective _ u
    exact DFunLike.congr_fun he v

theorem prod_eq_zero (p : α → FundamentalGroup C x) (l : List α) (hl : n < l.length) :
    (l.map (fun i => of R x n (p i) - 1)).prod = 0 := by
  suffices h : (l.map (fun i => LoopAlgebra.of R x (p i) - 1)).prod ∈
      LoopAlgebra.I R x ^ l.length by
    simpa [map_list_prod, Function.comp_def] using
      (project_eq_zero (n := n) _).mpr (Ideal.pow_le_pow_right hl h)
  clear hl
  induction l with
  | nil => simp [Submodule.pow_zero]
  | cons _ _ ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, Ideal.IsTwoSided.pow_succ]
    exact Ideal.mul_mem_mul (LoopAlgebra.of_sub_mem _) ih

end LoopRing

namespace PathBasis

variable (b : PathBasis C α)

def loopBetti (R : Type*) [CommRing R] (x : C) (n : ℕ) :
    LoopAlgebra R x →ₐ[R] TWords R α n :=
  MonoidAlgebra.lift R _ _ ((b.bettiSeries R n).loopHom x)

@[simp] theorem loopBetti_of (p : FundamentalGroup C x) :
    b.loopBetti R x n (LoopAlgebra.of R x p) = b.betti R n p :=
  MonoidAlgebra.lift_of _ _

@[simp] theorem aug_loopBetti (u : LoopAlgebra R x) :
    aug (b.loopBetti R x n u) = LoopAlgebra.augmentation u :=
  DFunLike.congr_fun (f := aug.comp (b.loopBetti R x n))
    (LoopAlgebra.alg_ext (by simp)) u

theorem orderGE_loopBetti (n : ℕ) {u : LoopAlgebra R x} {m : ℕ}
    (h : u ∈ LoopAlgebra.I R x ^ m) : (b.loopBetti R x n u).OrderGE m := by
  induction m generalizing u with
  | zero => simp
  | succ m ih =>
    rw [Ideal.IsTwoSided.pow_succ] at h
    refine Submodule.mul_induction_on h ?_ ?_
    · intro u hu v hv
      have hu' : (b.loopBetti R x n u).OrderGE 1 := by
        rw [orderGE_one, aug_loopBetti]; exact hu
      rw [map_mul, Nat.add_comm]
      exact hu'.mul (ih hv)
    · intro _ _ h1 h2
      rw [map_add]
      exact h1.add h2

def loopCoordHom (R : Type*) [CommRing R] (x : C) (n : ℕ) :
    LoopRing R x n →ₐ[R] TWords R α n :=
  Ideal.Quotient.liftₐ _ (b.loopBetti R x n) fun _ h =>
    (orderGE_succ_iff _).mp (b.orderGE_loopBetti n h)

theorem loopCoordHom_project (u : LoopAlgebra R x) :
    b.loopCoordHom R x n (LoopRing.project n u) = b.loopBetti R x n u := rfl

@[simp] theorem loopCoordHom_of (p : FundamentalGroup C x) :
    b.loopCoordHom R x n (LoopRing.of R x n p) = b.betti R n p := by
  rw [← LoopRing.project_of, loopCoordHom_project, loopBetti_of]

variable [Finite α]

def loopCoordInv (R : Type*) [CommRing R] (x : C) (n : ℕ) :
    TWords R α n →ₐ[R] LoopRing R x n :=
  Series.eval (fun i => LoopRing.of R x n (b.gen x i) - 1) (LoopRing.prod_eq_zero _)

theorem loopCoordInv_X (i : α) :
    b.loopCoordInv R x n (X i) = LoopRing.of R x n (b.gen x i) - 1 := eval_X ..

theorem loopCoordInv_betti (p : FundamentalGroup C x) :
    b.loopCoordInv R x n (b.betti R n p) = LoopRing.of R x n p := by
  have h : (b.loopCoordInv R x n).toMonoidHom.comp ((b.bettiSeries R n).loopHom x) =
      LoopRing.of R x n := by
    apply b.hom_ext
    intro i
    change b.loopCoordInv R x n (b.betti R n (b.gen x i)) = _
    rw [betti_gen, map_add, map_one, loopCoordInv_X, add_comm, sub_add_cancel]
  exact DFunLike.congr_fun h p

/-- The intrinsic Betti loop ring is the word ring. -/
def loopEquiv (R : Type*) [CommRing R] (x : C) (n : ℕ) :
    LoopRing R x n ≃ₐ[R] TWords R α n :=
  AlgEquiv.ofAlgHom (b.loopCoordHom R x n) (b.loopCoordInv R x n)
    (Series.alg_ext fun i => by
      rw [AlgHom.comp_apply, loopCoordInv_X, map_sub, map_one, loopCoordHom_of, betti_gen]
      simp)
    (LoopRing.alg_ext fun p => by
      rw [AlgHom.comp_apply, loopCoordHom_of, loopCoordInv_betti, AlgHom.id_apply])

@[simp] theorem loopEquiv_project (u : LoopAlgebra R x) :
    b.loopEquiv R x n (LoopRing.project n u) = b.loopBetti R x n u :=
  b.loopCoordHom_project u

@[simp] theorem loopEquiv_of (p : FundamentalGroup C x) :
    b.loopEquiv R x n (LoopRing.of R x n p) = b.betti R n p :=
  b.loopCoordHom_of p

theorem loopBetti_eq_zero (u : LoopAlgebra R x) :
    b.loopBetti R x n u = 0 ↔ u ∈ LoopAlgebra.I R x ^ (n+1) := by
  rw [← loopEquiv_project, EmbeddingLike.map_eq_zero_iff, LoopRing.project_eq_zero]

omit [Finite α] in
theorem trunc_loopBetti {m : ℕ} (h : Bound.fin m ≤ .fin n) (u : LoopAlgebra R x) :
    trunc h (b.loopBetti R x n u) = b.loopBetti R x m u :=
  DFunLike.congr_fun (f := (trunc h).comp (b.loopBetti R x n))
    (LoopAlgebra.alg_ext (by simp)) u

theorem orderGE_loopBetti_iff {m : ℕ} (h : m ≤ n+1) (u : LoopAlgebra R x) :
    (b.loopBetti R x n u).OrderGE m ↔ u ∈ LoopAlgebra.I R x ^ m := by
  cases m with
  | zero => simp [Submodule.pow_zero]
  | succ m =>
    have hm : Bound.fin m ≤ .fin n := by simpa using h
    rw [← trunc_eq_zero hm, trunc_loopBetti, loopBetti_eq_zero]

end PathBasis

/-- Linearized homotopy classes. -/
abbrev PathModule (R : Type*) [CommRing R] (x y : C) := πpath x y →₀ R

namespace PathModule

def of (R : Type*) [CommRing R] (p : πpath x y) : PathModule R x y :=
  Finsupp.single p 1

@[elab_as_elim]
theorem induction {P : PathModule R x y → Prop}
    (zero : P 0) (add : ∀ u v, P u → P v → P (u + v))
    (smul : ∀ (r : R) u, P u → P (r • u))
    (path : ∀ p, P (of R p))
    (u : PathModule R x y) : P u := by
  refine Finsupp.induction_linear u zero add ?_
  intro p r
  simpa [of] using smul r _ (path p)

/-- Composition product. -/
def comp : PathModule R y z →ₗ[R] PathModule R x y →ₗ[R] PathModule R x z :=
  Finsupp.linearCombination R fun q =>
    Finsupp.linearCombination R fun p => of R (p.trans q)

@[simp] theorem comp_of (q : πpath y z) (p : πpath x y) :
    comp (of R q) (of R p) = of R (p.trans q) := by simp [comp, of]

@[simp] theorem refl_comp (u : PathModule R x y) :
    comp (of R (.refl y)) u = u := by
  induction u using PathModule.induction <;> simp [*]

@[simp] theorem comp_refl (u : PathModule R x y) :
    comp u (of R (.refl x)) = u := by
  induction u using PathModule.induction <;> simp [*]

theorem comp_assoc {a : C}
    (u : PathModule R y z) (v : PathModule R x y) (w : PathModule R a x) :
    comp (comp u v) w = comp u (comp v w) := by
  induction w using PathModule.induction with
  | path _ =>
    induction v using PathModule.induction with
    | path _ =>
      induction u using PathModule.induction <;> simp [*]
    | _ => simp [*]
  | _ => simp [*]

/-- For loops, this module is the loop group algebra. -/
def toLoopAlgebra : PathModule R x x ≃ₗ[R] LoopAlgebra R x :=
  (MonoidAlgebra.coeffLinearEquiv R).symm

@[simp] theorem toLoopAlgebra_of (p : πpath x x) :
    toLoopAlgebra (of R p) = LoopAlgebra.of R x p := rfl

@[simp] theorem toLoopAlgebra_comp (u v : PathModule R x x) :
    toLoopAlgebra (comp u v) = toLoopAlgebra u * toLoopAlgebra v := by
  induction u using PathModule.induction with
  | path _ =>
    induction v using PathModule.induction with
    | path _ =>
      rw [comp_of, toLoopAlgebra_of, toLoopAlgebra_of, toLoopAlgebra_of, ← map_mul,
          FundamentalGroup.mul_def]
    | _ => simp [*, mul_add]
  | _ => simp [*, add_mul]

/-- Right action by a power of the augmentation ideal at x. -/
def right (R : Type*) [CommRing R] (x y : C) (m : ℕ) : Submodule R (PathModule R x y) :=
  Submodule.span R {w | ∃ u v, toLoopAlgebra v ∈ LoopAlgebra.I R x ^ m ∧ comp u v = w}

/-- Left action by a power of the augmentation ideal at y. -/
def left (R : Type*) [CommRing R] (x y : C) (m : ℕ) : Submodule R (PathModule R x y) :=
  Submodule.span R {w | ∃ u v, toLoopAlgebra u ∈ LoopAlgebra.I R y ^ m ∧ comp u v = w}

end PathModule

/-- Intrinsic Betti path quotient. -/
abbrev PathQuotient (R : Type*) [CommRing R] (x y : C) (n : ℕ) :=
  PathModule R x y ⧸ PathModule.right R x y (n+1)

def PathQuotient.project (n : ℕ) : PathModule R x y →ₗ[R] PathQuotient R x y n :=
  Submodule.mkQ _

def PathQuotient.of (R : Type*) [CommRing R] (n : ℕ) (p : πpath x y) : PathQuotient R x y n :=
  project n (PathModule.of R p)

namespace PathBasis
open PathModule hiding of

variable (b : PathBasis C α)

def pathBetti (R : Type*) [CommRing R] (n : ℕ) :
    PathModule R x y →ₗ[R] TWords R α n :=
  Finsupp.linearCombination R (b.betti R n)

@[simp] theorem pathBetti_of (p : πpath x y) :
    b.pathBetti R n (PathModule.of R p) = b.betti R n p := by
  simp [pathBetti, PathModule.of]

@[simp] theorem loopBetti_toLoopAlgebra (u : PathModule R x x) :
    b.loopBetti R x n (toLoopAlgebra u) = b.pathBetti R n u := by
  induction u using PathModule.induction <;> simp [*]

@[simp] theorem pathBetti_comp (u : PathModule R y z) (v : PathModule R x y) :
    b.pathBetti R n (comp u v) = b.pathBetti R n u * b.pathBetti R n v := by
  induction u using PathModule.induction with
  | path _ =>
    induction v using PathModule.induction <;> simp [*, mul_add]
  | _ => simp [*, add_mul]

theorem orderGE_of_right {m : ℕ} {w : PathModule R x y} (h : w ∈ right R x y m) :
    (b.pathBetti R n w).OrderGE m := by
  induction h using Submodule.span_induction with
  | mem _ hw =>
    obtain ⟨u,v,hv,rfl⟩ := hw
    rw [pathBetti_comp, ← b.loopBetti_toLoopAlgebra v]
    exact (b.orderGE_loopBetti n hv).mul_left _
  | zero => simp
  | add _ _ _ _ i j => rw [map_add]; exact i.add j
  | smul _ _ _ i => rw [map_smul]; exact i.smul _

theorem orderGE_of_left {m : ℕ} {w : PathModule R x y} (h : w ∈ left R x y m) :
    (b.pathBetti R n w).OrderGE m := by
  induction h using Submodule.span_induction with
  | mem _ hw =>
    obtain ⟨u,v,hu,rfl⟩ := hw
    rw [pathBetti_comp, ← b.loopBetti_toLoopAlgebra u]
    exact (b.orderGE_loopBetti n hu).mul_right _
  | zero => simp
  | add _ _ _ _ i j => rw [map_add]; exact i.add j
  | smul _ _ _ i => rw [map_smul]; exact i.smul _

def pathCoord (R : Type*) [CommRing R] (n : ℕ) :
    PathQuotient R x y n →ₗ[R] TWords R α n :=
  (right R x y (n+1)).liftQ (b.pathBetti R n) fun _ h =>
    LinearMap.mem_ker.mpr <| (orderGE_succ_iff _).mp <| b.orderGE_of_right h

theorem pathCoord_project (w : PathModule R x y) :
    b.pathCoord R n (PathQuotient.project n w) = b.pathBetti R n w := rfl

variable [Finite α]

theorem orderGE_iff_right {m : ℕ} (hm : m ≤ n+1) (w : PathModule R x y) :
    (b.pathBetti R n w).OrderGE m ↔ w ∈ right R x y m := by
  refine ⟨fun h => ?_, b.orderGE_of_right⟩
  refine Submodule.subset_span ⟨PathModule.of R (b.refPath x y),
    comp (PathModule.of R (b.refPath y x)) w, ?_, ?_⟩
  · rwa [← b.orderGE_loopBetti_iff hm, loopBetti_toLoopAlgebra, pathBetti_comp,
         pathBetti_of, betti_refPath, one_mul]
  · rw [← comp_assoc]; simp

theorem orderGE_iff_left {m : ℕ} (hm : m ≤ n+1) (w : PathModule R x y) :
    (b.pathBetti R n w).OrderGE m ↔ w ∈ left R x y m := by
  refine ⟨fun h => ?_, b.orderGE_of_left⟩
  refine Submodule.subset_span ⟨comp w (PathModule.of R (b.refPath y x)),
    PathModule.of R (b.refPath x y), ?_, ?_⟩
  · rwa [← b.orderGE_loopBetti_iff hm, loopBetti_toLoopAlgebra, pathBetti_comp,
         pathBetti_of, betti_refPath, mul_one]
  · rw [comp_assoc]; simp

include b in
theorem left_eq_right (m : ℕ) : left R x y m = right R x y m :=
  Submodule.ext fun w =>
    (b.orderGE_iff_left (Nat.le_succ m) w).symm.trans (b.orderGE_iff_right (Nat.le_succ m) w)

theorem pathBetti_eq_zero (w : PathModule R x y) :
    b.pathBetti R n w = 0 ↔ w ∈ right R x y (n+1) := by
  rw [← orderGE_succ_iff, b.orderGE_iff_right le_rfl]

theorem pathBetti_surjective :
    Function.Surjective (b.pathBetti R n : PathModule R x y → _) := by
  intro f
  change f ∈ LinearMap.range _
  induction f using b.betti_induction x y with
  | add _ _ i j => exact Submodule.add_mem _ i j
  | smul r _ i => exact Submodule.smul_mem _ r i
  | path p => exact ⟨_, b.pathBetti_of p⟩

/-- The intrinsic Betti path module is the word space. -/
def pathEquiv (R : Type*) [CommRing R] (x y : C) (n : ℕ) :
    PathQuotient R x y n ≃ₗ[R] TWords R α n :=
  .ofBijective (b.pathCoord R n) (by
    constructor
    · refine LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ fun w h => ?_)
      exact (b.pathBetti_eq_zero w).mp (LinearMap.mem_ker.mp h)
    · intro f
      obtain ⟨w, rfl⟩ := b.pathBetti_surjective (x := x) (y := y) f
      exact ⟨_, b.pathCoord_project w⟩)

@[simp] theorem pathEquiv_project (w : PathModule R x y) :
    b.pathEquiv R x y n (PathQuotient.project n w) = b.pathBetti R n w :=
  b.pathCoord_project w

@[simp] theorem pathEquiv_of (p : πpath x y) :
    b.pathEquiv R x y n (PathQuotient.of R n p) = b.betti R n p :=
  b.pathBetti_of p

theorem pathEquiv_comp_project (u : PathModule R y z) (v : PathModule R x y) :
    b.pathEquiv R x z n (PathQuotient.project n (comp u v)) =
      b.pathEquiv R y z n (PathQuotient.project n u) *
      b.pathEquiv R x y n (PathQuotient.project n v) := by simp

theorem pathEquiv_right_action (u : PathModule R x y) (g : LoopAlgebra R x) :
    b.pathEquiv R x y n (PathQuotient.project n (comp u (toLoopAlgebra.symm g))) =
      b.pathEquiv R x y n (PathQuotient.project n u) *
      b.loopEquiv R x n (LoopRing.project n g) := by
  rw [pathEquiv_comp_project, pathEquiv_project (w := toLoopAlgebra.symm g),
      ← loopBetti_toLoopAlgebra, LinearEquiv.apply_symm_apply, loopEquiv_project]

/-- For loops, the intrinsic path quotient as a module is the
intrinsic loop ring. -/
def pathLoopEquiv (R : Type*) [CommRing R] (x : C) (n : ℕ) :
    PathQuotient R x x n ≃ₗ[R] LoopRing R x n :=
  (b.pathEquiv R x x n).trans (b.loopEquiv R x n).symm.toLinearEquiv

theorem pathLoopEquiv_project (w : PathModule R x x) :
    b.pathLoopEquiv R x n (PathQuotient.project n w) =
      LoopRing.project n (toLoopAlgebra w) := by
  apply (b.loopEquiv R x n).injective
  rw [loopEquiv_project, loopBetti_toLoopAlgebra, ← pathEquiv_project]
  exact AlgEquiv.apply_symm_apply ..

variable {β : Type*} [Finite β]

theorem changeBasis_pathEquiv (b' : PathBasis C β) (w : PathQuotient R x y n) :
    b.changeBasis R n b' x y (b.pathEquiv R x y n w) = b'.pathEquiv R x y n w := by
  obtain ⟨u,hu⟩ := Submodule.mkQ_surjective _ w
  change PathQuotient.project n u = w at hu
  subst w
  rw [pathEquiv_project, pathEquiv_project]
  induction u using PathModule.induction <;> simp [*]

theorem changeBasis_loopEquiv (b' : PathBasis C β) (u : LoopRing R x n) :
    b.changeBasis R n b' x x (b.loopEquiv R x n u) = b'.loopEquiv R x n u := by
  obtain ⟨u, rfl⟩ := LoopRing.project_surjective _ u
  obtain ⟨w, rfl⟩ := toLoopAlgebra.surjective u
  simpa using b.changeBasis_pathEquiv b' (PathQuotient.project n w)

end PathBasis

end OAI.NumberTheory.Transcendence.Curves
