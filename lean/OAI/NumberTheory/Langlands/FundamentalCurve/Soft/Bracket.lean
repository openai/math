module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Bracket presentation

Scalar images alone do not in general pull back as modules. For our orders,
taking the whole strand of dyadic subdivisions and using product powers with
a bit of slack gives a canonical module. In this file we set up this variation
on the soft system comparison lemma, as an explicit reconstruction formula.
-/

@[expose] public section
noncomputable section


namespace OAI.NumberTheory.Langlands.FundamentalCurve.Soft

open Function Filter

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

def deg (n : ℕ) := 2 ^ n + 2

theorem deg_succ (n) : deg n * 2 = deg (n+1) + 2 := by
  unfold deg; rw [pow_succ, add_mul]

/-- A tower of scalar image ideals at dyadic heights 1, 1/2, 1/4, ... -/
@[ext] structure Strand (R : Type) [CommRing R] where
  val : ℕ → Ideal R
  step n : val n = val (n+1) * val (n+1)
  directed (n) {x y} : x ∈ val n → y ∈ val n → ∃ z ∈ val n, z ∣ x ∧ z ∣ y

namespace Strand

instance : CoeFun (Strand R) (fun _ => ℕ → Ideal R) := ⟨val⟩



variable (A : Strand R)

theorem square {n x} (h : x ∈ A (n+1)) : x^2 ∈ A n := by
  rw [A.step n, pow_two]; exact Ideal.mul_mem_mul h h

def gen {n x} (h : x ∈ A n) : (Σ n, A n) →₀ R :=
  Finsupp.single ⟨n, x, h⟩ 1

inductive Rel : ((Σ n, A n) →₀ R) → Prop
| scale {n x} (h : x ∈ A n) (t : R) :
    Rel (A.gen ((A n).mul_mem_left t h) - t^deg n • A.gen h)
| step {n x} (h : x ∈ A (n+1)) :
    Rel (A.gen (A.square h) - x^2 • A.gen h)

def span : Submodule R ((Σ n, A n) →₀ R) := Submodule.span R {v | A.Rel v}

/-- The canonical module reconstructed from the tower. -/
def Mod := ((Σ n, A n) →₀ R) ⧸ A.span

instance : AddCommGroup A.Mod := by unfold Mod; infer_instance
instance : Module R A.Mod := Submodule.Quotient.module _

def proj : ((Σ n, A n) →₀ R) →ₗ[R] A.Mod := A.span.mkQ

/-- Bracket generator [n,x], representing x^(2^n+2). -/
def br {n x} (h : x ∈ A n) := A.proj (A.gen h)



variable {A}

theorem proj_rel {v} (h : A.Rel v) : A.proj v = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span h)

variable (A)

theorem br_congr {n x y} {h : x ∈ A n} {k : y ∈ A n} (e : x = y) :
    A.br h = A.br k := by subst y; rfl

theorem scale {n x} (h : x ∈ A n) (t : R) :
    A.br ((A n).mul_mem_left t h) = t^deg n • A.br h := by
  simpa only [br, map_sub, map_smul, sub_eq_zero] using proj_rel (.scale h t)

theorem down {n x} (h : x ∈ A (n+1)) :
    A.br (A.square h) = x^2 • A.br h := by
  simpa only [br, map_sub, map_smul, sub_eq_zero] using proj_rel (.step h)

variable {A}

@[elab_as_elim]
theorem Mod.induction {motive : A.Mod → Prop} (v : A.Mod)
    (zero : motive 0)
    (add : ∀ v w, motive v → motive w → motive (v+w))
    (gen : ∀ {n x} (h : x ∈ A n) (t : R), motive (t • A.br h)) :
    motive v := by
  obtain ⟨w,rfl⟩ := (show Surjective A.proj from A.span.mkQ_surjective) v
  induction w using Finsupp.induction_linear with
  | zero => rwa [map_zero]
  | add f g a b => rw [map_add]; exact add _ _ a b
  | single i t =>
    obtain ⟨n,x,h⟩ := i
    simpa [br, ← A.proj.map_smul, Strand.gen, ← Finsupp.single_smul] using gen h t

/-- Presentation universal property. -/
theorem exists_lift {M : Type} [AddCommGroup M] [Module R M]
    (f : ∀ {n x}, x ∈ A n → M)
    (scale : ∀ {n x} (h : x ∈ A n) t, f ((A n).mul_mem_left t h) = t^deg n • f h)
    (step : ∀ {n x} (h : x ∈ A (n+1)), f (A.square h) = x^2 • f h) :
    ∃ F : A.Mod →ₗ[R] M, ∀ {n x} (h : x ∈ A n), F (A.br h) = f h := by
  let g := Finsupp.lift M R (Σ n, A n) (fun i => f i.2.2)
  have e {n x} (h : x ∈ A n) : g (A.gen h) = f h := by
    simp [gen, g]
  have k : A.span ≤ g.ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ (h : A.Rel _)
    change g _ = 0
    cases h <;> simp only [map_sub, map_smul, e, sub_eq_zero]
    case scale h t => exact scale h t
    case step h => exact step h
  exact ⟨A.span.liftQ g k, fun h => e h⟩

theorem exists_augment (A : Strand R) :
    ∃ F : A.Mod →ₗ[R] R, ∀ {n x} (h : x ∈ A n), F (A.br h) = x ^ deg n := by
  refine exists_lift _ (fun _ _ => mul_pow ..) ?_
  intro n x h
  rw [← pow_mul, mul_comm 2, deg_succ, pow_add, smul_eq_mul, mul_comm]

def aug (A : Strand R) : A.Mod →ₗ[R] R := A.exists_augment.choose

theorem aug_br (A : Strand R) {n x} (h : x ∈ A n) :
    A.aug (A.br h) = x ^ deg n := A.exists_augment.choose_spec h

theorem two_pow (A : Strand R) (n : ℕ) : A 0 = A n ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rwa [pow_succ', pow_mul, pow_two, ← A.step]



theorem aug_mem {v : A.Mod} : A.aug v ∈ A 0 := by
  induction v using Mod.induction with
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add _ _ a b => rw [map_add]; exact Ideal.add_mem _ a b
  | @gen n x h t =>
    rw [map_smul, aug_br, deg, pow_add, A.two_pow n]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow h _))

theorem root {n m : ℕ} {x} (h : x ∈ A n ^ m) :
    ∃ y ∈ A n, y^m ∣ x := by
  induction m generalizing x with
  | zero => exact ⟨0, Ideal.zero_mem _, by simp⟩
  | succ m ih =>
    rw [pow_succ] at h
    refine Submodule.smul_induction_on h ?_ ?_
    · intro x hx y hy
      obtain ⟨_,hu,a⟩ := ih hx
      obtain ⟨z,hz,c,d⟩ := A.directed n hu hy
      exact ⟨z,hz, by rw [pow_succ]; exact mul_dvd_mul ((pow_dvd_pow_of_dvd c _).trans a) d⟩
    · rintro _ _ ⟨_,hu,a⟩ ⟨_,hv,b⟩
      obtain ⟨z,hz,c,d⟩ := A.directed n hu hv
      exact ⟨z,hz, dvd_add ((pow_dvd_pow_of_dvd c _).trans a) ((pow_dvd_pow_of_dvd d _).trans b)⟩

theorem up {n x} (h : x ∈ A n) : ∃ y ∈ A (n+1), ∃ t, x = t * y^2 := by
  rw [A.step, ← pow_two] at h
  obtain ⟨_,hy,t,rfl⟩ := root h
  exact ⟨_,hy,t,mul_comm ..⟩

theorem scale_of {n x y} (h : x ∈ A n) (k : y ∈ A n) (t : R) (e : x = t * y) :
    A.br h = t ^ deg n • A.br k := by subst x; exact A.scale k t

theorem divides {n x} (h : x ∈ A n) : ∃ v : A.Mod, A.br h = x • v := by
  obtain ⟨y,k,t,rfl⟩ := up h
  rw [scale_of h (A.square k) t rfl, A.down k]
  refine ⟨t^(2^n+1) • A.br k, ?_⟩
  rw [smul_smul, smul_smul, mul_right_comm, ← pow_succ']
  rfl

theorem zero_of {n x} (h : x ∈ A n) (e : x = 0) : A.br h = 0 := by
  subst x; obtain ⟨v,h⟩ := divides h; rwa [zero_smul] at h

def Pure (v : A.Mod) (n : ℕ) : Prop :=
  ∃ (x : R) (h : x ∈ A n) (t : R), v = t • A.br h

theorem Pure.step {v : A.Mod} {n} : Pure v n → Pure v (n+1) := by
  rintro ⟨_,h,t,rfl⟩
  obtain ⟨y,k,u,rfl⟩ := up h
  rw [scale_of h (A.square k) u rfl, A.down k, smul_smul, smul_smul]
  exact ⟨y,k,_,rfl⟩


theorem Pure.add {v w : A.Mod} {n} : Pure v n → Pure w n → Pure (v+w) n := by
  rintro ⟨_,h,t,rfl⟩ ⟨_,k,u,rfl⟩
  obtain ⟨z,l,⟨a,rfl⟩,⟨b,rfl⟩⟩ := A.directed _ h k
  rw [scale_of h l a (mul_comm ..), scale_of k l b (mul_comm ..),
    smul_smul, smul_smul, ← add_smul]
  exact ⟨z,l,_,rfl⟩

theorem eventually_pure (v : A.Mod) : ∀ᶠ n in atTop, Pure v n := by
  induction v using Mod.induction with
  | zero => exact Eventually.of_forall fun _ => ⟨_,Ideal.zero_mem _,0,(zero_smul ..).symm⟩
  | add _ _ h k => exact (h.and k).mono fun _ e => e.1.add e.2
  | @gen n x h t =>
    filter_upwards [eventually_ge_atTop n] with m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨x,h,t,rfl⟩
    | succ _ _ ih => exact ih.step

theorem subsingleton (h : ∀ n, A n = ⊥) : Subsingleton A.Mod := by
  have k (v : A.Mod) : v = 0 := by
    obtain ⟨n,x,l,t,rfl⟩ := (eventually_pure v).exists
    rw [zero_of l (show x ∈ (⊥ : Ideal R) from h n ▸ l), smul_zero]
  exact ⟨fun a b => (k a).trans (k b).symm⟩



def Regular (A : Strand R) : Prop := ∀ n, ∃ x ∈ A n, IsRegular x

theorem Regular.divisor (r : A.Regular) {n x} (h : x ∈ A n) :
    ∃ y ∈ A n, IsRegular y ∧ y ∣ x := by
  obtain ⟨_,k,r⟩ := r n
  obtain ⟨y,l,d,_,rfl⟩ := A.directed n h k
  exact ⟨y,l,r.of_mul_left,d⟩

theorem Regular.injective (r : A.Regular) : Injective A.aug := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro v
  obtain ⟨n,_,h,t,rfl⟩ := (eventually_pure v).exists
  obtain ⟨x,k,q,u,rfl⟩ := r.divisor h
  rw [scale_of h k u (mul_comm ..), smul_smul, map_smul, aug_br, smul_eq_mul]
  intro e
  have t0 : t * u^deg n = 0 := (q.pow (deg n)).right (e.trans (zero_mul _).symm)
  rw [t0, zero_smul]

theorem range_aug (s : ∀ x ∈ A 0, ∃ n, x ∈ A n ^ deg n) :
    A.aug.range = A 0 := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_,rfl⟩; exact aug_mem
  · intro x h
    obtain ⟨n,k⟩ := s x h
    obtain ⟨y,l,t,rfl⟩ := root k
    exact ⟨t • A.br l, by rw [map_smul, aug_br, smul_eq_mul, mul_comm]⟩



/-! ### Functoriality -/

variable {B : Strand S} {C : Strand T} {f : R →+* S} {g : S →+* T}

structure Over (A : Strand R) (B : Strand S) (f : R →+* S) : Prop where
  mem {n x} : x ∈ A n → f x ∈ B n

namespace Over

theorem refl (A : Strand R) : Over A A (RingHom.id R) := ⟨fun h => h⟩
theorem trans (e : Over A B f) (d : Over B C g) : Over A C (g.comp f) :=
  ⟨fun h => d.mem (e.mem h)⟩

variable (e : Over A B f)

theorem exists_map : ∃ F : A.Mod →ₛₗ[f] B.Mod,
    ∀ {n x} (h : x ∈ A n), F (A.br h) = B.br (e.mem h) := by
  let := Module.compHom B.Mod f
  obtain ⟨F,k⟩ := exists_lift (fun h => B.br (e.mem h))
    (by
      intro n x h t
      change _ = f (t^deg n) • B.br (e.mem h)
      rw [map_pow, ← B.scale (e.mem h)]
      exact B.br_congr (map_mul ..))
    (by
      intro n x h
      change _ = f (x^2) • B.br (e.mem h)
      conv_rhs => rw [map_pow, ← B.down (e.mem h)]
      exact B.br_congr (map_pow ..))
  exact ⟨⟨F.toAddHom, F.map_smul⟩,k⟩

def map : A.Mod →ₛₗ[f] B.Mod := e.exists_map.choose

theorem br {n x} (h : x ∈ A n) : e.map (A.br h) = B.br (e.mem h) :=
  e.exists_map.choose_spec h

theorem id (v : A.Mod) : (refl A).map v = v := by
  obtain ⟨n,x,h,t,rfl⟩ := (eventually_pure v).exists
  rw [map_smul, br]

theorem comp (d : Over B C g) (v) : d.map (e.map v) = (e.trans d).map v := by
  obtain ⟨n,x,h,t,rfl⟩ := (eventually_pure v).exists
  rw [map_smulₛₗ, map_smulₛₗ, map_smulₛₗ, br, br, br]
  rfl

theorem aug (v) : B.aug (e.map v) = f (A.aug v) := by
  obtain ⟨n,x,h,t,rfl⟩ := (eventually_pure v).exists
  rw [map_smulₛₗ, map_smul, map_smul, br, aug_br, aug_br,
    smul_eq_mul, smul_eq_mul, map_mul, map_pow]

end Over

instance : PartialOrder (Strand R) :=
  PartialOrder.lift val (fun _ _ => Strand.ext)

theorem over {B : Strand R} (h : A ≤ B) : Over A B (RingHom.id R) :=
  ⟨fun {_ _} z => h _ z⟩

/-- Canonical transitions. -/
def incl {B : Strand R} (h : A ≤ B) : A.Mod →ₗ[R] B.Mod := (over h).map

end OAI.NumberTheory.Langlands.FundamentalCurve.Soft.Strand

