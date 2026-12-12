module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Lens
public import OAI.NumberTheory.Transcendence.Arith.Local.StdEmb
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Arch
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtTrans

/-!
# Geometric Galois matrices and lenses

We use automorphisms of ℂ to simplify functoriality at a general
coefficient field; the resulting slots read off the continuous representation
of the absolute Galois group, via restriction onto that group.
-/

@[expose] public noncomputable section

open AlgebraicGeometry Matrix

namespace OAI.NumberTheory.Transcendence
open Groups Arith.Local

namespace MumfordTate.Spec

variable {K : Type} [Field K] {s : K →+* ℂ}

lemma galAt_place (σ : GalAt s) :
    (Sp.map s).pt (Sp.pt σ.val.toRingHom) = Sp.pt s := by
  rw [Sp.map_pt, Sp.toRingHom_pt]
  exact congrArg Sp.pt (RingHom.ext σ.property)

end MumfordTate.Spec
open MumfordTate.Spec

namespace Cell.Frames

variable {K : Type} [Field K] {s : K →+* ℂ} {X : Cell (SchFT K)}
variable {i : ℤ} {n : Type} [DecidableEq n] [Fintype n] (r : X.Frames s i n)

local instance ppFact (p : Nat.Primes) : Fact (Nat.Prime p) := ⟨p.2⟩


/-- Matrix of Galois on cohomology, reading geometric fibers over ℂ
with two different places to ℂ. -/
def etAt (p : Nat.Primes) (σ : GalAt s) : GL n ℚ_[p] :=
  glBetween ℚ_[p]
    (fun j => (X.bc (Sp.map s)).etLift p i (galAt_place σ⁻¹) (r.b j))
    (fun j => (X.bc (Sp.map s)).etLift p i (galAt_place 1) (r.b j))

/-- Lens on cohomology of a cell in frames. -/
def lens : Lens s n where
  P := 1
  T
    | .hod t => r.hod t
    | .et p σ => GeneralLinearGroup.map (stdEmb p) (r.etAt p σ)

lemma lens_hod (t) : r.lens.T (.hod t) = r.hod t := rfl

lemma lens_et (p σ) :
    r.lens.T (.et p σ) = GeneralLinearGroup.map (stdEmb p) (r.etAt p σ) := rfl

end Cell.Frames

end OAI.NumberTheory.Transcendence
