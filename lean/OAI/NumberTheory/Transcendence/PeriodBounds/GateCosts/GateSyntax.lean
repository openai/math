module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.PageGate
public import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.FourthMoment


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation CAT ComplexGL
open Filter Topology
open scoped BigOperators

/-- Log-det absolute value removed. -/
def level {Q : Type} [Fintype Q] [DecidableEq Q]
    (g : ComplexGL Q) : Matrix Q Q ℂ :=
  (Real.exp (-drone g) : ℂ) • g.val

variable {ι : Type} {b : ChargeScale ι} {X Y : Safe b.arch}

abbrev Tube (X : Safe b.arch) := ∀ i, ComplexGL (X i)

def BoundedSurj (g : Tube X) : Prop :=
  ∃ d : X ⇝ X, ∀ i, d.mat i = level (g i)

open Classical in
def glide (g : Tube X) : X ⇝ X :=
  if h : BoundedSurj g then h.choose else idG

def center {Q : Type} [Fintype Q] (d : Q → ℝ) (q : Q) : ℝ :=
  d q - 𝔼 i, d i

def sd {Q : Type} [Fintype Q] (d : Q → ℝ) : ℝ := √(𝔼 i, center d i ^ 2)

/-- Raw drift. The chosen SVD uses *pre*normalized logs, so center before RMS. -/
def drift (g : Tube X) (i : ι) : ℝ := b.t i * sd (pitch (g i))

def Light (g : Tube X) : Prop :=
  ∃ C, ∀ᶠ i in b.U, drift g i ≤ C

def peak (g : Tube X) : ℝ := limUnder b.U (drift g)

namespace Tube

def par (g : Tube X) (h : Tube Y) : Tube (X ◇ Y) :=
  fun i => (g i).kronecker (h i)

def rewire (e : ∀ i, X i ≃ Y i) (g : Tube X) : Tube Y :=
  fun i => wire (e i) (g i)

def blocks (g : ∀ i, X i → ComplexGL (Y i)) : Tube (X ◇ Y) :=
  fun i => block (g i)

end Tube

/-- Diagonal via exponents. -/
def bend {X : Safe b.arch} (p : ∀ i, X i → ℂ) : Tube X :=
  fun i => wave (p i)

open MatrixApprox

section Page

variable {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
  (F : ThermalInput) (n : ℕ)

abbrev Site (F : ThermalInput) (n : ℕ) (i : F.ι) := Fin (pageLen F.B n i)

/-- Matrix on page from (possibly separate) gates per site. -/
def spread (i : F.ι) : (Site F n i → ComplexGL Q) →* ComplexGL (F.page n Q i) :=
  (wire (show (Site F n i → Q) ≃ F.page n Q i from Equiv.refl _)).toMonoidHom.comp
    (MonoidHom.toHomUnits
      { toFun := fun (g : Site F n i → ComplexGL Q) => piKronecker fun j => (g j).val
        map_one' := piKronecker_one
        map_mul' := fun _ _ => piKronecker_mul .. })

/-- Tensor power. -/
def wind : (F.ι → ComplexGL Q) →* Tube (F.page n Q) where
  toFun g i := spread F n i fun _ => g i
  map_one' := funext fun i => (spread F n i).map_one
  map_mul' g h := funext fun i => (spread F n i).map_mul (fun _ => g i) (fun _ => h i)

/-- Fixed one-site gate, iterated over the page. -/
def ride (g : ComplexGL Q) : F.page n Q ⇝ F.page n Q :=
  glide (wind F n fun _ => g)

/-- Sitewise gates controlled by labels on another register. -/
def send {X : Safe F.b.arch} :
    (∀ i, X i → Site F n i → ComplexGL Q) →* Tube (X ◇ F.page n Q) where
  toFun g := Tube.blocks fun i x => spread F n i (g i x)
  map_one' := by funext i; simp [Tube.blocks]; exact map_one block
  map_mul' g h := by
    funext i
    simp only [Tube.blocks, Pi.mul_apply, map_mul]
    exact map_mul block (fun x => spread F n i (g i x)) (fun x => spread F n i (h i x))

end Page

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
