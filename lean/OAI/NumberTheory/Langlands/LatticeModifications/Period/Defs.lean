module

public import OAI.NumberTheory.Langlands.LatticeModifications.Period.Local
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Data

/-!
# Physical presentation: rational bounds

We specify periods by adèlic matrices. At a donor prime, the local frame of a trajectory
varies with the clock; its given finite component is then used merely as a reference.
`atP` sets the donor component to an actual rational bound. At all other primes and at
infinity a period is constant throughout a trajectory. `real` sends the rational column
vector to the physical frame; `fin` sends the local standard lattice to the rational
coordinates. This file encodes the rational bounds alone without any trajectory.

We use trivial level marks here; the actual level will be encoded in the non-donor
finite matrices (trivial auxiliary summand; cf. `tag:reading`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Matrix Filter
open Period

structure Period (ι : Type) [Fintype ι] [DecidableEq ι] where
  real : GL ι ℝ
  fin (p : ℕ) [Fact p.Prime] : GL ι ℚ_[p]
  restricted : ∀ᶠ p in cofinite, ∀ [Fact p.Prime], lat (fin p) = lat 1

namespace Period

variable {ι : Type}

/-- View a rational vector at a finite prime or infinity. -/
def place (K : Type*) [Field K] [CharZero K] : (ι → ℚ) →ₗ[ℚ] (ι → K) :=
  LinearMap.pi fun i ↦ (Algebra.linearMap ℚ K).comp (LinearMap.proj i)

lemma place_apply (K : Type*) [Field K] [CharZero K] (x : ι → ℚ) (i : ι) :
    place K x i = (x i : K) := by simp [place]

variable [Fintype ι] [DecidableEq ι] (Λ : Period ι)

def rat : AddSubgroup (ι → ℚ) where
  carrier := {x | ∀ p [Fact p.Prime], place ℚ_[p] x ∈ lat (Λ.fin p)}
  zero_mem' p hp := by rw [map_zero]; exact zero_mem _
  add_mem' hx hy p hp := by rw [map_add]; exact add_mem (hx p) (hy p)
  neg_mem' hx p hp := by rw [map_neg]; exact neg_mem (hx p)

lemma mem_rat {x : ι → ℚ} :
    x ∈ Λ.rat ↔ ∀ p [Fact p.Prime], place ℚ_[p] x ∈ lat (Λ.fin p) := Iff.rfl

def phys : (ι → ℚ) →+ (ι → ℝ) :=
  (lin Λ.real).toLinearMap.toAddMonoidHom.comp (place ℝ).toAddMonoidHom

lemma phys_apply (x : ι → ℚ) : Λ.phys x = lin Λ.real (place ℝ x) := rfl

lemma phys_injective : Function.Injective Λ.phys := by
  intro x y h
  have : place ℝ x = place ℝ y := (lin Λ.real).injective h
  funext i
  simpa [place_apply] using congrFun this i

def ml : Compression.ML ι Unit :=
  Λ.rat.map (Λ.phys.prod 0)

lemma mem_ml {x : Compression.G ι Unit} :
    x ∈ Λ.ml ↔ ∃ y ∈ Λ.rat, Λ.phys y = x.1 := by
  simp [ml, Prod.ext_iff]

/-- The original rational coordinates. -/
def coords : Λ.ml ≃+ Λ.rat :=
  (AddEquiv.ofBijective
    (((Λ.phys.prod (0 : _ →+ Unit)).comp Λ.rat.subtype).codRestrict Λ.ml
      (fun x ↦ ⟨_, x.property, rfl⟩))
    ⟨fun _ _ h ↦ Subtype.ext (Λ.phys_injective (congrArg (fun (x : Λ.ml) ↦ x.val.1) h)), by
      rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩⟩).symm

lemma coords_symm (x : Λ.rat) : (Λ.coords.symm x).val = (Λ.phys x, ()) := rfl

lemma phys_coords (x : Λ.ml) : Λ.phys (Λ.coords x) = x.val.1 := by
  obtain ⟨x, rfl⟩ := Λ.coords.symm.surjective x
  rw [AddEquiv.apply_symm_apply]; rfl

variable {p : ℕ} [Fact p.Prime]

def atP (g : GL ι ℚ_[p]) : Period ι where
  real := Λ.real
  fin q _ := if h : p = q then h ▸ g else Λ.fin q
  restricted := by
    filter_upwards [Λ.restricted, eventually_cofinite_ne p] with q h hpq
    intro _
    rw [dite_eq_right (Ne.symm hpq)]
    exact h

variable (g b : GL ι ℚ_[p])

@[simp] lemma real_atP : (Λ.atP g).real = Λ.real := rfl

@[simp] lemma phys_atP : (Λ.atP g).phys = Λ.phys := rfl

@[simp] lemma fin_atP : (Λ.atP g).fin p = g := dite_eq_left rfl

lemma fin_atP_of_ne {q : ℕ} [Fact q.Prime] (h : q ≠ p) :
    (Λ.atP g).fin q = Λ.fin q := dite_eq_right (Ne.symm h)

/-- The projection from the real lattice to the local lattice. -/
def projP : (Λ.atP g).ml →+ lat g :=
  ((place ℚ_[p]).toAddMonoidHom.comp
    ((Λ.atP g).rat.subtype.comp (Λ.atP g).coords.toAddMonoidHom)).codRestrict
    _ fun x ↦ by
      have := ((Λ.atP g).coords x).property p
      rw [fin_atP] at this
      exact this

lemma projP_val (x : (Λ.atP g).ml) :
    (Λ.projP g x).val = place ℚ_[p] ((Λ.atP g).coords x) := rfl

/-- Compression data when top and bottom are `g` and `b`. -/
def mark : Compression.Mark ι Unit (.ofFinite (Rel g b)) where
  J := (Λ.atP g).ml
  digit := (digit g b).toAddMonoidHom.comp (Λ.projP g)

/-- Calibration term. -/
def logVol : ℝ :=
  Real.log |(Λ.real.det : ℝ)| -
    ∑ᶠ p : Nat.Primes, letI : Fact p.val.Prime := ⟨p.property⟩
      Real.log ‖((Λ.fin p.val).det : ℚ_[p.val])‖

end Period
end OAI.NumberTheory.Langlands.LatticeModifications
