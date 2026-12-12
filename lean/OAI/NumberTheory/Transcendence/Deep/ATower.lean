module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Algebra.Module.ZMod

/-!
# Concrete adic towers

For adic cohomology we use towers of abelian groups `A n` killed by `p^n`,
with transition maps and their inverse limit `A.Lim`. To avoid scalar diamonds,
levels carry their ℤp-module structures as data. Homomorphisms into each level
or the limit commute with ℤp-scalars automatically.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep

open IsLocalRing
universe u v w
variable {p : ℕ} [Fact p.Prime]

section
variable {M N : Type*} [AddCommGroup M] [Module ℤ_[p] M]
  [AddCommGroup N] [Module ℤ_[p] N]

lemma mem_adic (n : ℕ) (x : M) :
    x ∈ ((maximalIdeal ℤ_[p]) ^ n • ⊤ : Submodule ℤ_[p] M) ↔ ∃ y, p ^ n • y = x := by
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, Submodule.mem_top, true_and]

/-- Automatic scalar compatibility. -/
lemma adic_smul [IsHausdorff (maximalIdeal ℤ_[p]) N]
    (f : M →+ N) (a : ℤ_[p]) (x : M) : f (a • x) = a • f x := by
  apply (IsHausdorff.eq_iff_smodEq (I := maximalIdeal ℤ_[p])).2
  intro n
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n a)
  rw [SModEq.sub_mem, mem_adic]
  refine ⟨f (b • x) - b • f x, ?_⟩
  conv_rhs => rw [sub_eq_iff_eq_add.mp hb]
  simp only [smul_sub, add_smul, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, map_add,
    map_nsmul, add_sub_add_right_eq_sub]

variable (p) [IsHausdorff (maximalIdeal ℤ_[p]) N]

/-- Package an additive map as ℤp-linear. -/
def adicLinear (f : M →+ N) : M →ₗ[ℤ_[p]] N where
  toAddHom := f.toAddHom
  map_smul' := adic_smul f

@[simp] lemma adicLinear_apply (f : M →+ N) (x : M) : adicLinear p f x = f x := rfl
end

/-- Upgrade an abelian group killed by `p^n` to a ℤp-module. -/
abbrev torsionModule {M : Type*} [AddCommGroup M] {n : ℕ} (h : ∀ x : M, p ^ n • x = 0) :
    Module ℤ_[p] M :=
  letI := AddCommGroup.zmodModule h
  Module.compHom M (PadicInt.toZModPow n)

/-- A tower of abelian groups, level n killed by `p^n`. Scalar structures,
though automatic (see `torsionModule`), are included as data for definitional equality. -/
structure ATower (p : ℕ) [Fact p.Prime] where
  X (n : ℕ) : Type u
  [add : ∀ n, AddCommGroup (X n)]
  [moduleInst : ∀ n, Module ℤ_[p] (X n)]
  kill (n : ℕ) (x : X n) : p ^ n • x = 0
  map {m n : ℕ} (h : m ≤ n) : X n →+ X m
  map_self {n} (x : X n) : map le_rfl x = x
  map_map {m n k} (h : m ≤ n) (g : n ≤ k) (x : X k) :
    map h (map g x) = map (h.trans g) x

attribute [instance] ATower.add ATower.moduleInst
attribute [simp] ATower.map_self ATower.map_map

namespace ATower

instance : CoeFun (ATower p) (fun _ => ℕ → Type _) := ⟨X⟩

variable (A : ATower p)
variable {m n : ℕ}

instance (n : ℕ) : IsHausdorff (maximalIdeal ℤ_[p]) (A n) :=
  ⟨fun _ h => by
    obtain ⟨x, rfl⟩ := (mem_adic _ _).mp (SModEq.zero.mp (h n))
    exact A.kill n x⟩

@[simp] lemma map_smul_adic (h : m ≤ n) (a : ℤ_[p]) (x : A n) :
    A.map h (a • x) = a • A.map h x := adic_smul _ _ _

/-- Concrete inverse limit. -/
structure Lim where
  val (n : ℕ) : A n
  compat {m n : ℕ} (h : m ≤ n) : A.map h (val n) = val m

attribute [simp] Lim.compat

namespace Lim

variable {A}
instance : CoeFun A.Lim (fun _ => ∀ n, A n) := ⟨val⟩

@[ext] lemma ext {x y : A.Lim} (h : ∀ n, x n = y n) : x = y := by
  cases x; cases y; exact mk.injEq .. |>.mpr (funext h)

lemma val_injective : Function.Injective (val : A.Lim → _) :=
  fun _ _ h => ext (congrFun h)

instance : Zero A.Lim := ⟨⟨0, by simp⟩⟩
instance : Add A.Lim := ⟨fun x y => ⟨x.val + y.val, by simp⟩⟩
instance : Neg A.Lim := ⟨fun x => ⟨-x.val, by simp⟩⟩
instance : Sub A.Lim := ⟨fun x y => ⟨x.val - y.val, by simp⟩⟩
instance : SMul ℕ A.Lim := ⟨fun k x => ⟨k • x.val, by simp⟩⟩
instance : SMul ℤ A.Lim := ⟨fun k x => ⟨k • x.val, by simp⟩⟩
instance : SMul ℤ_[p] A.Lim := ⟨fun k x => ⟨k • x.val, by simp⟩⟩

instance : AddCommGroup A.Lim :=
  val_injective.addCommGroup val rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module ℤ_[p] A.Lim :=
  Function.Injective.module _
    (⟨⟨val, rfl⟩, fun _ _ => rfl⟩ : A.Lim →+ ∀ n, A n) val_injective (fun _ _ => rfl)

@[simp] lemma zero_apply : (0 : A.Lim) n = 0 := rfl
@[simp] lemma add_apply (x y : A.Lim) : (x + y) n = x n + y n := rfl
@[simp] lemma neg_apply (x : A.Lim) : (-x) n = - x n := rfl
@[simp] lemma sub_apply (x y : A.Lim) : (x - y) n = x n - y n := rfl
@[simp] lemma nsmul_apply (a : ℕ) (x : A.Lim) : (a • x) n = a • x n := rfl
@[simp] lemma zsmul_apply (a : ℤ) (x : A.Lim) : (a • x) n = a • x n := rfl
@[simp] lemma smul_apply (a : ℤ_[p]) (x : A.Lim) : (a • x) n = a • x n := rfl

end Lim

instance : IsHausdorff (maximalIdeal ℤ_[p]) A.Lim where
  haus' x h := by
    ext n
    obtain ⟨y, rfl⟩ := (mem_adic _ _).mp (SModEq.zero.mp (h n))
    exact A.kill n (y n)

def proj (n : ℕ) : A.Lim →ₗ[ℤ_[p]] A n where
  toFun x := x n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma proj_apply (n : ℕ) (x : A.Lim) : A.proj n x = x n := rfl

variable {A}

/-- Map into a limit. -/
def liftAdd {M : Type*} [AddCommGroup M] (f : ∀ n : ℕ, M →+ A n)
    (h : ∀ {m n} (g : m ≤ n) x, A.map g (f n x) = f m x) : M →+ A.Lim where
  toFun x := ⟨fun n => f n x, fun _ => h _ _⟩
  map_zero' := Lim.ext fun _ => map_zero _
  map_add' _ _ := Lim.ext fun _ => map_add _ _ _

@[simp] lemma liftAdd_apply {M : Type*} [AddCommGroup M] (f : ∀ n : ℕ, M →+ A n)
    (h : ∀ {m n} (g : m ≤ n) x, A.map g (f n x) = f m x) (x : M) (n : ℕ) :
    liftAdd f h x n = f n x := rfl

/-- Levelwise homomorphism. -/
structure Hom (A : ATower.{u} p) (B : ATower.{v} p) where
  f (n : ℕ) : A n →+ B n
  comm {m n : ℕ} (h : m ≤ n) (x : A n) : B.map h (f n x) = f m (A.map h x)

attribute [simp] Hom.comm

namespace Hom

variable {B C : ATower p}

@[ext] lemma ext {f g : A.Hom B} (h : ∀ n x, f.f n x = g.f n x) : f = g := by
  cases f; cases g
  exact mk.injEq .. |>.mpr (funext fun n => AddMonoidHom.ext (h n))

def lim (f : A.Hom B) : A.Lim →ₗ[ℤ_[p]] B.Lim :=
  adicLinear p (liftAdd (fun n => (f.f n).comp (A.proj n).toAddMonoidHom) (by simp))

@[simp] lemma lim_apply (f : A.Hom B) (x : A.Lim) (n : ℕ) :
    f.lim x n = f.f n (x n) := rfl

def id (A : ATower p) : A.Hom A where
  f _ := AddMonoidHom.id _
  comm _ _ := rfl

@[simp] lemma id_f (n : ℕ) : (id A).f n = AddMonoidHom.id _ := rfl
@[simp] lemma id_lim : (id A).lim = LinearMap.id := rfl

def comp (g : B.Hom C) (f : A.Hom B) : A.Hom C where
  f n := (g.f n).comp (f.f n)
  comm := by simp

@[simp] lemma comp_f (g : B.Hom C) (f : A.Hom B) (n : ℕ) :
    (g.comp f).f n = (g.f n).comp (f.f n) := rfl
@[simp] lemma comp_lim (g : B.Hom C) (f : A.Hom B) :
    (g.comp f).lim = g.lim.comp f.lim := rfl

lemma lim_injective (f : A.Hom B) (hf : ∀ n, Function.Injective (f.f n)) :
    Function.Injective f.lim :=
  fun _ _ h => Lim.ext (fun n => hf n (congrArg (fun z : B.Lim => z n) h))

lemma lim_bijective (f : A.Hom B) (hf : ∀ n, Function.Bijective (f.f n)) :
    Function.Bijective f.lim := by
  refine ⟨f.lim_injective (fun n => (hf n).1), fun x => ?_⟩
  choose y hy using (fun n => (hf n).2 (x n))
  refine ⟨⟨y, ?_⟩, Lim.ext hy⟩
  intro m n h
  apply (hf m).1
  rw [← f.comm, hy, hy, x.compat]

end Hom
end ATower

end OAI.NumberTheory.Transcendence.Deep
