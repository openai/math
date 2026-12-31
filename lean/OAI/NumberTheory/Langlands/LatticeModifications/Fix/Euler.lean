module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Localization.FractionRing
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Idxs.StepZip

/-! # Euler factors for fixed chains

Numerical form of `cyc:euler`, Paper 4. The geometric Euler-class interpretation
is not part of this file.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fix

open Step

/-- Polynomial coefficients in the coordinate characters of the torus. -/
abbrev Coord (n : ℕ) (E : Type) (R : Type*) [CommRing R] :=
  MvPolynomial (E × Fin n) R

/- Use an opaque copy of the rational function field for performance. -/
universe u

structure FracModel (n : ℕ) (E : Type) (R : Type u) [Field R] where
  carrier : Type u
  [field : Field carrier]
  [alg : Algebra (Coord n E R) carrier]
  isFrac : IsFractionRing (Coord n E R) carrier
  coeff : R →+* carrier
  coeff_eq (r : R) : coeff r = algebraMap (Coord n E R) _ (MvPolynomial.C r)

opaque fracModel (n : ℕ) (E : Type) (R : Type u) [Field R] : FracModel n E R :=
  { carrier := FractionRing (Coord n E R)
    isFrac := inferInstance
    coeff := (algebraMap (Coord n E R) _).comp MvPolynomial.C
    coeff_eq _ := rfl }

/-- Rational function coefficients. Used with `R = ℚ` and `R = ℂ`. -/
def Frac (n : ℕ) (E : Type) (R : Type*) [Field R] :=
  (fracModel n E R).carrier

section

/- Ensure algebra diamond commutes definitionally when R = ℚ. -/
@[instance_reducible] def fieldVia {R K : Type*} [Field R] [inst : Field K] (f : R →+* K) :
    Field K :=
  { inst with
    ratCast := fun q => f q
    ratCast_def := fun q => (map_ratCast f q).trans (DivisionRing.ratCast_def q)
    qsmul := fun q x => f q * x
    qsmul_def := fun _ _ => rfl }

variable (n : ℕ) (E : Type) (R : Type*) [Field R]

instance : Field (Frac n E R) :=
  @fieldVia R _ _ (fracModel n E R).field (fracModel n E R).coeff

instance : Algebra (Coord n E R) (Frac n E R) := (fracModel n E R).alg
instance : IsFractionRing (Coord n E R) (Frac n E R) := (fracModel n E R).isFrac
instance : Algebra R (Frac n E R) :=
  RingHom.toAlgebra (S := Frac n E R) (fracModel n E R).coeff

instance [CharZero R] : CharZero (Frac n E R) :=
  ⟨fun _ _ h => Nat.cast_injective (R := R) ((algebraMap R (Frac n E R)).injective (by
    rwa [map_natCast, map_natCast]))⟩

lemma coeff_eq (r : R) : algebraMap R (Frac n E R) r =
    algebraMap (Coord n E R) _ (MvPolynomial.C r) :=
  (fracModel n E R).coeff_eq _

instance : IsScalarTower R (Coord n E R) (Frac n E R) :=
  .of_algebraMap_eq' (RingHom.ext (coeff_eq n E R))
end

variable {n : ℕ} {E : Type}

section
variable (R : Type*) [Field R] {S : Type*} [Field S]

/-- A coordinate character viewed in the fraction field. -/
def z (e : E) (i : Fin n) : Frac n E R :=
  algebraMap (Coord n E R) _ (MvPolynomial.X (e, i))

lemma z_injective (e : E) : Function.Injective (z (n := n) R e) := by
  intro i j h
  exact (Prod.mk.inj <|
    MvPolynomial.X_injective <|
      IsFractionRing.injective (Coord n E R) (Frac n E R) h).2

variable {R} (f : R →+* S)

/-- The natural map changing coefficients. -/
def fieldMap (f : R →+* S) : Frac n E R →+* Frac n E S :=
  IsFractionRing.lift (g := (algebraMap (Coord n E S) _).comp (MvPolynomial.map f))
    ((IsFractionRing.injective _ _).comp <| MvPolynomial.map_injective f f.injective)

lemma fieldMap_algebraMap (x : Coord n E R) :
    fieldMap f (algebraMap _ _ x) =
    algebraMap (Coord n E S) (Frac n E S) (MvPolynomial.map f x) :=
  IsFractionRing.lift_algebraMap _ _

@[simp]
lemma fieldMap_z (e : E) (i : Fin n) : fieldMap f (z R e i) = z S e i := by
  simp [z, fieldMap_algebraMap]

@[simp]
lemma fieldMap_scalar (r : R) :
    fieldMap f (algebraMap _ (Frac n E R) r) = algebraMap _ _ (f r) := by
  rw [coeff_eq, fieldMap_algebraMap, MvPolynomial.map_C, ← coeff_eq]

end

variable {R S : Type*} [CommRing R] [CommRing S] (w : E → Fin n → R)
variable {A B : List (Step n E)}

/-- Grassmannian Euler factor in quotient convention (`I` indexes the quotient). -/
def eg (v : Fin n → R) (I : Finset (Fin n)) : R :=
  ∏ i ∈ I, ∏ j ∈ Iᶜ, (v i - v j)

/-- Euler factor of one step. -/
def factor (s : Step n E) (i : s.Idx) : R :=
  (if s.down then 1 else (-1) ^ s.dim) * eg (w s.factor) i.1

/-- Euler factor along a fixed word of steps. -/
def total (a : Idxs A) : R :=
  ∏ j, factor w (A.get j) (a j)

section
variable [IsDomain R] {w}

lemma eg_ne_zero {v : Fin n → R} (h : Function.Injective v) (I : Finset (Fin n)) :
    eg v I ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hi =>
    Finset.prod_ne_zero_iff.mpr fun _ hj => sub_ne_zero.mpr fun heq =>
      (Finset.mem_compl.mp hj) (h heq ▸ hi)

lemma factor_ne_zero (h : ∀ e, Function.Injective (w e)) (s : Step n E) (i : s.Idx) :
    factor w s i ≠ 0 :=
  mul_ne_zero (by split <;> simp) (eg_ne_zero (h _) i.1)

lemma total_ne_zero (h : ∀ e, Function.Injective (w e)) (a : Idxs A) :
    total w a ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => factor_ne_zero h _ (a j)

end

variable (f : R →+* S)

lemma map_eg (v : Fin n → R) (I : Finset (Fin n)) :
    f (eg v I) = eg (f ∘ v) I := by
  simp [eg]

lemma map_factor (s : Step n E) (i : s.Idx) :
    f (factor w s i) = factor (fun e => f ∘ w e) s i := by
  by_cases h : s.down <;> simp [factor, h, map_eg]

lemma map_total (a : Idxs A) :
    f (total w a) = total (fun e => f ∘ w e) a := by
  simp [total, map_factor]

lemma factor_down (s : Step n E) (i : s.Idx) (h : s.down) :
    factor w s i = eg (w s.factor) i.1 := by
  simp [factor, h]

lemma factor_up (s : Step n E) (i : s.Idx) (h : ¬s.down) :
    factor w s i = (-1) ^ s.dim * eg (w s.factor) i.1 := by
  simp [factor, h]

lemma factor_rev (s : Step n E) (i : s.Idx) :
    factor w s.rev i = (-1) ^ s.dim * factor w s i := by
  cases h : s.down <;> simp [factor, h, ← mul_assoc, ← mul_pow]

lemma eg_compl (v : Fin n → R) (I : Finset (Fin n)) :
    eg v Iᶜ = (-1) ^ (I.card * (n - I.card)) * eg v I := by
  unfold eg
  rw [compl_compl, Finset.prod_comm]
  calc
    _ = ∏ i ∈ I, ∏ j ∈ Iᶜ, -1 * (v i - v j) := by simp
    _ = _ := by simp only [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul,
      Finset.card_compl, Fintype.card_fin]; rw [Nat.mul_comm]

lemma factor_up_compl (s : Step n E) (i : s.Idx) (h : ¬s.down) :
    factor w s i = eg (w s.factor) i.1ᶜ := by
  rw [factor_up w _ _ h, eg_compl, i.2, dim]

@[simp]
lemma total_join (ab : Idxs A × Idxs B) :
    total w (Idxs.join A B ab) = total w ab.1 * total w ab.2 :=
  Idxs.prod_join (factor w) ab

@[simp]
lemma total_nil (a : Idxs ([] : List (Step n E))) :
    total w a = 1 := by
  unfold total
  exact Fin.prod_univ_zero _

@[simp]
lemma total_singleton (s : Step n E) (i : s.Idx) :
    total w (Idxs.singleton s i) = factor w s i :=
  Idxs.prod_singleton (factor w) s i

lemma total_dual (a : Idxs A) :
    total w (Idxs.dual A a) = (-1) ^ (∑ j, (A.get j).dim) * total w a := by
  simp only [total, Idxs.prod_dual (factor w), factor_rev, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]

lemma total_rename {E' : Type} (w' : E' → Fin n → R) (e : E → E') (a : Idxs A) :
    total w' (Idxs.rename e A a) = total (w' ∘ e) a :=
  Idxs.prod_rename (factor w') e a

end OAI.NumberTheory.Langlands.LatticeModifications.Fix
