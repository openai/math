module

public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import OAI.NumberTheory.Transcendence.Curves.Paths.GalRel
public import OAI.NumberTheory.Transcendence.IteratedPeriods.PuncturedLineVariation
public import OAI.Analysis.Nash.Basic

/-!
# Arithmetic monodromy of punctured-line variations

The comparison at the zero section transports profinite monodromy
along changes of embedding. A Tate vector generates the integral
lattice under monodromy.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Matrix Groups Curves OAI.Analysis.Nash

variable {ι : Type} {x : ι → ℂ}

/-- The line, as an affine curve. -/
def PuncturedLineFamily.line (B : PuncturedLineFamily x) (y : ι → ℂ) : Line ℂ :=
  .punctured (Finset.univ.image (B.pole y))

def projectLoop {L : Line ℂ} {τ : ℂ →+* ℂ} {u : Sol τ L.R}
    (hu : u L.t = 0) (p : Path u u) : Path (0 : ℂ) 0 :=
  (p.map (Sol.continuous_apply L.t)).cast hu.symm hu.symm

/-- D from coordinates at the zero section over y to coordinates over σ y
intertwines monodromy of profinite loops on the two lines. For use when the
puncture coordinates match up by σ. -/
def PuncturedLineVariation.IntertwinesProfiniteMonodromy {B : PuncturedLineFamily x} {n : Type} [DecidableEq n] [Fintype n]
    (W : PuncturedLineVariation B n) (y : ι → ℂ) (σ : GalC) (D : GL n ℤ_[2]) : Prop :=
  let L := B.line y
  let g : Gal(ℂ/ℚ) := AlgEquiv.ofRingEquiv (f := σ) (map_ratCast σ)
  let cast := GeneralLinearGroup.map (n := n) (Int.castRingHom ℤ_[2])
  ∀ (u : Sol (RingHom.id ℂ) L.R) (u' : Sol σ.toRingHom L.R)
    (hu : u L.t = 0) (hu' : u' L.t = 0),
  ∃ (S : ProPath u u → GL n ℤ_[2]) (S' : ProPath u' u' → GL n ℤ_[2]),
    Continuous S ∧ Continuous S' ∧
    (∀ p, S (.of (.mk p)) = cast (W.mon y (projectLoop hu p))) ∧
    (∀ p, S' (.of (.mk p)) = cast (W.mon (σ ∘ y) (projectLoop hu' p))) ∧
    (∀ p p', ProPath.GalRel g p p' → D * S p = S' p' * D)

variable [Fintype ι]

/-- Seed variation, with cyclic Tate cyclicTateVector at zero.

* `deck y σ` is used when y and σy lie on the transverse domain and σ commutes
  with certain auxiliary functions. Only needed near x (take small domain).
* No cocycle condition.
* Nash condition on auxiliary functions includes analyticity.
-/
structure ArithmeticLineVariation (B : PuncturedLineFamily x) (n : Type) [DecidableEq n] [Fintype n]
    extends PuncturedLineVariation B n where
  q : ℕ
  cyclicTateVector : n → ℤ
  eigen (y) : y ∈ B.U →
    (fun i => (cyclicTateVector i : ℂ)) ∈ hodgeSpace (hod y 0) (-(q : ℤ), -(q : ℤ))
  spans : Submodule.span ℤ {v | ∃ p, B.Valid x p ∧ v = (mon x p).val *ᵥ cyclicTateVector} = ⊤
  deck : (ι → ℂ) → GalC → GL n ℤ_[2]
  aux : Set ((ι → ℂ) → ℂ)
  finite_aux : aux.Finite
  nash (f) : f ∈ aux → NashAt x f
  pole_mem (i) : (fun y => B.pole y i) ∈ aux
  natural (y) (σ : GalC) : y ∈ B.U → σ ∘ y ∈ B.U → (∀ f ∈ aux, σ (f y) = f (σ ∘ y)) →
    toPuncturedLineVariation.IntertwinesProfiniteMonodromy y σ (deck y σ)
  fixed (y) (σ : GalC) : y ∈ B.U → σ ∘ y ∈ B.U → (∀ f ∈ aux, σ (f y) = f (σ ∘ y)) →
    (deck y σ).val *ᵥ (fun i => (cyclicTateVector i : ℤ_[2])) =
      ((cyclotomicCharacter ℂ 2 σ : ℤ_[2]) ^ q) • fun i => (cyclicTateVector i : ℤ_[2])

end OAI.NumberTheory.Transcendence.IteratedPeriods
