module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FppfClosed
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Localization.Integer

/-!
# A homogeneous matrix closure test for closedness

Suppose that over a commutative ring, whenever the regular-representation equations for
a finite multiplication table (homogenized) work in matrices, they also have scalar
solutions. This property passes to localizations by homogeneity. Thus positive finite free
covers split on every principal open.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatSat

abbrev Ix (n : ℕ) := Fin (n+1)
abbrev Mat (n : ℕ) (R : Type*) := Matrix (Ix n) (Ix n) R

/-- Slots: homogenizer, unit coordinates, product coefficients as matrix entries. -/
abbrev Slot (n : ℕ) := Option (Ix n ⊕ Ix n × Ix n × Ix n)

/-- Relations: unit, commutativity, multiplication. -/
abbrev Rel (n : ℕ) := Option ((Ix n × Ix n) ⊕ (Ix n × Ix n))

variable {n : ℕ} {A B : Type*} [Ring A] [Ring B]

def defect (t : Slot n → A) (y : Ix n → A) : Rel n → A
| none => (∑ i, t (some (.inl i)) * y i) - t none * t none
| some (.inl (i,j)) => y i * y j - y j * y i
| some (.inr (i,j)) => (∑ k, t (some (.inr (i,k,j))) * y k) - y i * y j

theorem defect_map (f : A →+* B) (t : Slot n → A) (y : Ix n → A) (p : Rel n) :
    defect (f ∘ t) (f ∘ y) p = f (defect t y p) := by
  rcases p with _|(_|_) <;> simp [defect]

variable {R S : Type*} [CommRing R] [CommRing S]

theorem defect_smul [Algebra R A] (r : R) (t : Slot n → A) (y : Ix n → A) (p : Rel n) :
    defect (r • t) (r • y) p = r • r • defect t y p := by
  rcases p with _|(_|_) <;>
    simp only [defect, Pi.smul_apply, smul_mul_assoc, mul_smul_comm, smul_sub, Finset.smul_sum]

def solves (t : Slot n → A) (y : Ix n → A) : Prop := ∀ p, defect t y p = 0

variable {t : Slot n → A} {y : Ix n → A}

theorem solves.map (h : solves t y) (f : A →+* B) : solves (f ∘ t) (f ∘ y) :=
  fun p => by rw [defect_map, h, map_zero]

theorem solves.of_injective {f : A →+* B} (h : solves (f ∘ t) (f ∘ y))
    (hf : Function.Injective f) : solves t y :=
  fun p => hf (by rw [← defect_map, h, map_zero])

theorem solves.smul [Algebra R A] (h : solves t y) (r : R) : solves (r • t) (r • y) :=
  fun p => by rw [defect_smul, h, smul_zero, smul_zero]

theorem solves.commute (h : solves t y) (i j : Ix n) : Commute (y i) (y j) :=
  sub_eq_zero.mp (h (some (.inl (i,j))))

/-- The given matrices. -/
def mats (t : Slot n → R) (i : Ix n) : Mat n R :=
  .of fun k j => t (some (.inr (i,k,j)))

def mdef (t : Slot n → R) : Rel n → Mat n R :=
  defect (algebraMap R (Mat n R) ∘ t) (mats t)

theorem mdef_map (f : R →+* S) (t : Slot n → R) (p : Rel n) :
    mdef (f ∘ t) p = f.mapMatrix (mdef t p) := by
  unfold mdef
  rw [← defect_map]
  congr 2
  ext i j k
  simp [Matrix.algebraMap_matrix_apply, apply_ite f]

theorem mdef_smul (r : R) (t : Slot n → R) (p : Rel n) :
    mdef (r • t) p = r • r • mdef t p := by
  unfold mdef
  rw [← defect_smul]
  congr 2
  funext i
  simp [Algebra.smul_def]

def Valid (t : Slot n → R) : Prop := ∀ p, mdef t p = 0

theorem Valid.solves {t : Slot n → R} (h : Valid t) :
    solves (algebraMap R (Mat n R) ∘ t) (mats t) := h

theorem Valid.smul {t : Slot n → R} (h : Valid t) (r : R) : Valid (r • t) :=
  fun p => by rw [mdef_smul, h, smul_zero, smul_zero]

/-- Scalar solutions to valid tables. -/
def Closed (R : Type*) [CommRing R] : Prop :=
  ∀ (n : ℕ) (t : Slot n → R), Valid t → ∃ y, solves t y

open IsLocalization

private theorem common_annihilator (M : Submonoid R) [Algebra R S] [IsLocalization M S]
    {ι : Type*} [Finite ι] (a : ι → R) (ha : ∀ i, algebraMap R S (a i) = 0) :
    ∃ m : M, ∀ i, (m : R) * a i = 0 := by
  classical
  let := Fintype.ofFinite ι
  choose m hm using fun i => (map_eq_zero_iff M S (a i)).mp (ha i)
  refine ⟨∏ i, m i, fun i => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Submonoid.coe_mul, mul_assoc, hm,
    mul_zero]

private theorem clear_valid (M : Submonoid R) [Algebra R S] [IsLocalization M S]
    (t : Slot n → R) (ht : Valid (algebraMap R S ∘ t)) :
    ∃ m : M, Valid ((m:R) • t) := by
  have h (p i j) : algebraMap R S (mdef t p i j) = 0 := by
    change (algebraMap R S).mapMatrix (mdef t p) i j = 0
    rw [← mdef_map, ht]
    rfl
  obtain ⟨m, hm⟩ := common_annihilator M (S := S)
    (fun w : Rel n × Ix n × Ix n => mdef t w.1 w.2.1 w.2.2) (fun w => h _ _ _)
  refine ⟨m, fun p => ?_⟩
  have e : (m:R) • mdef t p = 0 := Matrix.ext fun i j => hm (p,i,j)
  rw [mdef_smul, e, smul_zero]

theorem lift_valid (M : Submonoid R) [Algebra R S] [IsLocalization M S]
    {t : Slot n → S} (ht : Valid t) :
    ∃ (v : Slot n → R) (u : Sˣ), Valid v ∧ algebraMap R S ∘ v = (u : S) • t := by
  obtain ⟨m, h⟩ := exist_integer_multiples_of_finite M t
  choose v hv using h
  have e : algebraMap R S ∘ v = algebraMap R S (m : R) • t :=
    funext fun i => (hv i).trans (Algebra.smul_def _ _)
  obtain ⟨l, hl⟩ := clear_valid M (S := S) v (e ▸ ht.smul _)
  refine ⟨_, (map_units S (l*m)).unit, hl, ?_⟩
  rw [IsUnit.unit_spec, Submonoid.coe_mul, map_mul, mul_smul, ← e]
  funext i
  exact map_mul _ _ _

theorem Closed.localize (h : Closed R) (M : Submonoid R) (S : Type*) [CommRing S]
    [Algebra R S] [IsLocalization M S] : Closed S := by
  intro n t ht
  obtain ⟨v, u, hv, e⟩ := lift_valid M ht
  obtain ⟨y, hy⟩ := h n v hv
  have hay := (hy.map (algebraMap R S)).smul (↑u⁻¹ : S)
  rw [e, ← mul_smul, Units.inv_mul, one_smul] at hay
  exact ⟨_, hay⟩

section regular

variable [Algebra R S] (b : Module.Basis (Ix n) R S)

/-- Multiplication table for a basis. -/
def table : Slot n → R
| none => 1
| some (.inl i) => b.repr 1 i
| some (.inr (i,k,j)) => b.repr (b i * b j) k

theorem table_valid : Valid (table b) := by
  have h : solves (algebraMap R S ∘ table b) b := by
    rintro (_| (⟨i,j⟩ | ⟨i,j⟩)) <;>
      simp [defect, table, ← Algebra.smul_def, mul_comm (b _) (b _)]
  let f := Algebra.leftMulMatrix b
  have h₁ : algebraMap R _ ∘ table b =
      f.toRingHom ∘ (algebraMap R S ∘ table b) :=
    funext fun _ => (f.commutes _).symm
  have h₂ : mats (table b) = f.toRingHom ∘ b :=
    funext fun _ => Matrix.ext fun _ _ => (Algebra.leftMulMatrix_eq_repr_mul ..).symm
  change solves _ _
  rw [h₁, h₂]
  exact h.map _

theorem Closed.split (h : Closed R) (b : Module.Basis (Ix n) R S) : Nonempty (S →ₐ[R] R) := by
  obtain ⟨y, hy⟩ := h _ _ (table_valid b)
  let f := b.constr R y
  have fb := b.constr_basis R y
  change ∀ i, f (b i) = y i at fb
  have fr x : f x = ∑ i, b.repr x i * y i := by
    conv_lhs => rw [← b.sum_repr x, map_sum]
    simp [fb]
  have ext (x : S) (hx : ∀ j, f (x * b j) = f x * f (b j)) (z : S) :
      f (x * z) = f x * f z := by
    have e : f.comp (LinearMap.mul R S x) = (LinearMap.mul R R (f x)).comp f := b.ext hx
    exact DFunLike.congr_fun e z
  refine ⟨AlgHom.ofLinearMap f ?_ (fun x => ext x (fun i => ?_))⟩
  · rw [fr]
    simpa [defect, table, sub_eq_zero] using hy none
  · rw [mul_comm x, mul_comm (f x)]
    apply ext
    intro j
    rw [fr, fb, fb]
    exact sub_eq_zero.mp (hy (some (.inr (i,j))))

end regular

theorem Closed.fppfClosed (h : Closed R) : FppfClosed R :=
  fun x S _ _ _ _ _ _ _ => (h.localize (Submonoid.powers x) S).split

end OAI.NumberTheory.Langlands.FundamentalCurve.MatSat
