module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Complete intersections: formats and equations

Format `P`: expected dimension m (possibly zero), r equations of degrees
d ≥ 2, in M = m+r+1 variables. `Eqns`: tuples of homogeneous equations
in this format.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI

structure Format where
  m : ℕ
  r : ℕ
  d : Fin r → ℕ
  two_le : ∀ i, 2 ≤ d i

namespace Format

variable (P : Format)

abbrev M : ℕ := P.m + P.r + 1

/-- Index type of equations. -/
abbrev I := Fin P.r

/-- Index type of coordinates. -/
abbrev J := Fin P.M

/-- Exceptional formats for the cohomological hypothesis in cor:H-CI
(among positive-dimensional formats). -/
def Exceptional : Prop :=
  ((P.r = 1 ∨ P.r = 2) ∧ ∀ i, P.d i = 2) ∨
    (P.r = 1 ∧ (∀ i, P.d i = 3) ∧ P.m ≤ 2)

theorem pos (i : P.I) : 0 < P.d i := lt_of_lt_of_le (by decide) (P.two_le i)

end Format

structure Eqns (P : Format) (R : Type) [CommRing R] where
  polys : P.I → MvPolynomial P.J R
  homog : ∀ i, (polys i).IsHomogeneous (P.d i)

namespace Eqns

variable {P : Format} {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

instance : CoeFun (Eqns P R) (fun _ => P.I → MvPolynomial P.J R) := ⟨polys⟩

@[simp] theorem mk_apply (f : P.I → MvPolynomial P.J R) (h) (i : P.I) :
    (mk (P := P) f h) i = f i := rfl

@[ext] theorem ext {f g : Eqns P R} (h : ∀ i, f i = g i) : f = g := by
  cases f; cases g; cases funext h; rfl

def equivPi (P : Format) (R : Type) [CommRing R] :
    Eqns P R ≃ (∀ i, MvPolynomial.homogeneousSubmodule P.J R (P.d i)) where
  toFun f i := ⟨f i, f.homog i⟩
  invFun p := ⟨fun i => p i, fun i => (p i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup (Eqns P R) := (equivPi P R).addCommGroup
instance : Module R (Eqns P R) :=
  AddEquiv.module R ⟨equivPi P R, fun _ _ => rfl⟩

def proj (i : P.I) : Eqns P R →ₗ[R] MvPolynomial P.J R where
  toFun f := f i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (f g : Eqns P R)

@[simp] theorem zero_apply (i : P.I) : (0 : Eqns P R) i = 0 := rfl
@[simp] theorem add_apply (i : P.I) : (f + g) i = f i + g i := rfl
@[simp] theorem smul_apply (a : R) (i : P.I) : (a • f) i = a • f i := rfl
@[simp] theorem neg_apply (i : P.I) : (-f) i = -f i := rfl
@[simp] theorem sub_apply (i : P.I) : (f - g) i = f i - g i := rfl

@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (F : ι → Eqns P R) (i : P.I) :
    (∑ j ∈ s, F j) i = ∑ j ∈ s, F j i :=
  map_sum (proj (P := P) i) F s

def map (a : R →+* S) : Eqns P S :=
  ⟨fun i => MvPolynomial.map a (f i), fun i => (f.homog i).map a⟩

@[simp] theorem map_apply (a : R →+* S) (i : P.I) :
    f.map a i = MvPolynomial.map a (f i) := rfl
@[simp] theorem map_id : f.map (RingHom.id _) = f := ext fun _ => MvPolynomial.map_id _
theorem map_comp (a : R →+* S) (b : S →+* T) :
    f.map (b.comp a) = (f.map a).map b :=
  ext fun _ => (MvPolynomial.map_map _ _ _).symm

@[simp] theorem map_zero' (a : R →+* S) : (0 : Eqns P R).map a = 0 :=
  ext fun i => by simp
@[simp] theorem map_add' (a : R →+* S) : (f + g).map a = f.map a + g.map a :=
  ext fun i => by simp
@[simp] theorem map_smul' (a : R →+* S) (x : R) :
    (x • f).map a = a x • f.map a :=
  ext fun i => by simp [MvPolynomial.smul_eq_C_mul]

def ideal : Ideal (MvPolynomial P.J R) := Ideal.span (Set.range f)

theorem mem_ideal (i : P.I) : f i ∈ f.ideal :=
  Ideal.subset_span (Set.mem_range_self _)

end Eqns
end OAI.NumberTheory.Transcendence.MumfordTate.H.CI
