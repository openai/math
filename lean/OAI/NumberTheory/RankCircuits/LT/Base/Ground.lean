module
public import Mathlib.NumberTheory.Padics.ProperSpace
public import OAI.NumberTheory.RankCircuits.XL.Seed.NFBridge
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

abbrev Row := Option Nat.Primes

abbrev Ground (r : Row) : Type :=
  match r with
  | none => ℝ
  | some p => ℚ_[p]

abbrev Air (r : Row) : Type :=
  match r with
  | none => ℂ
  | some p => QL p

variable (r : Row)

instance : NontriviallyNormedField (Ground r) :=
  match r with
  | none => inferInstanceAs (NontriviallyNormedField ℝ)
  | some p => inferInstanceAs (NontriviallyNormedField ℚ_[p])

instance : NontriviallyNormedField (Air r) :=
  match r with
  | none => inferInstanceAs (NontriviallyNormedField ℂ)
  | some p => inferInstanceAs (NontriviallyNormedField (QL p))

instance : NormedAlgebra (Ground r) (Air r) :=
  match r with
  | none => inferInstanceAs (NormedAlgebra ℝ ℂ)
  | some p => inferInstanceAs (NormedAlgebra ℚ_[p] (QL p))

instance : ProperSpace (Ground r) := by cases r <;> dsimp [Ground] <;> infer_instance
instance : CharZero (Ground r) := by cases r <;> dsimp [Ground] <;> infer_instance
instance : CharZero (Air r) := by cases r <;> dsimp [Air] <;> infer_instance
instance : Algebra.IsAlgebraic (Ground r) (Air r) := by cases r <;> dsimp [Air, Ground] <;> infer_instance
instance : IsAlgClosed (Air r) := by cases r <;> dsimp [Air] <;> infer_instance

scoped instance (p : ℕ) [Fact p.Prime] : MeasurableSpace ℚ_[p] := borel _
scoped instance (p : ℕ) [Fact p.Prime] : BorelSpace ℚ_[p] := ⟨rfl⟩

scoped instance : MeasurableSpace (Ground r) := borel _
scoped instance : BorelSpace (Ground r) := ⟨rfl⟩

lemma Ground.dense : DenseRange (fun x : ℚ => (x : Ground r)) := by
  cases r with
  | none => exact Rat.denseRange_cast (𝕜:=ℝ)
  | some p => exact Padic.denseRange_ratCast p

abbrev GalAir := Gal(Air r/Ground r)

lemma Air.fixed (x : Air r) :
    (∃ y, algebraMap (Ground r) (Air r) y = x) ↔ ∀ g : GalAir r, g x = x := by
  have : IsAlgClosure (Ground r) (Air r) := ⟨inferInstance,inferInstance⟩
  exact InfiniteGalois.mem_range_algebraMap_iff_fixed x

def airLoc : GalAir r →* GQ :=
  match r with
  | some p => loc p
  | none => resC.comp (AlgEquiv.restrictScalarsHom ℚ)

def liftAir : QB →+* Air r :=
  match r with
  | some p => via p
  | none => arch

lemma lift_airLoc (g : GalAir r) (x : QB) : liftAir r (airLoc r g x) = g (liftAir r x) := by
  cases r
  · exact arch_resC (g.restrictScalars ℚ) x
  · exact via_loc _ g x

variable {r}

lemma galAir_arch (g : GalAir none) : g = 1 ∨ g = Complex.conjAe := by
  rcases Complex.real_algHom_eq_id_or_conj g.toAlgHom with h|h
  · exact Or.inl (AlgEquiv.coe_toAlgHom_injective h)
  · exact Or.inr (AlgEquiv.coe_toAlgHom_injective h)

lemma norm_galAir (g : GalAir r) (x : Air r) : ‖g x‖ = ‖x‖ := by
  cases r
  · rcases galAir_arch g with rfl|rfl <;> simp
  · exact norm_gloc g x

@[simp] lemma airLoc_some (p : Nat.Primes) : airLoc (some p) = loc p := rfl
@[simp] lemma liftAir_some (p : Nat.Primes) : liftAir (some p) = via p := rfl
@[simp] lemma liftAir_none : liftAir none = arch := rfl
@[simp] lemma airLoc_conj : airLoc none Complex.conjAe = conjInf := rfl
