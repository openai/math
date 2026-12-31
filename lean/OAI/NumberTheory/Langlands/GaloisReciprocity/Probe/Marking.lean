module

public import OAI.ArithmeticGeometry.Langlands.Marker.Tag
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Promise
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Marked
public import OAI.NumberTheory.Langlands.AbsGal.Abs

/-!
# Valid marking for P8 price bound

`Probe.Marking.Valid` *in addition to* validity of modulation `m`
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Marking

open ArithmeticGeometry.Langlands

open LinearAlgebra.Langlands.MatrixTape

variable {S : OpenSubgroup (AbsGal ℚ)}
variable {ι : Type} [Fintype ι] {L : Type} [NontriviallyNormedField L]

section
variable (mark : S → Marker ι L)

/-- Basic marking, including archimedean property. -/
structure Basic : Prop where
  valid g : (mark g).Valid
  continuous_cold : Continuous fun g => (mark g).cold
  continuous_hot : Continuous fun g => (mark g).hot
  chord {c} : Chord c → ∀ g, (mark g).Cross (mark (c * g))

/-- Ordinary toll away from ℓ. -/
def Ordinary (q : Nat.Primes) (c : ℕ) : Prop :=
  ∀ (α : ClosureHom ℚ ℚ_[q.val]) {w} (_ : w ∈ AbsGal.upperPlus _ ((c:ℝ) - 1))
    {h : S}, α.galMap w = h → ∀ g, mark (h * g) = mark g

variable [LocalFld L] [IsUltrametricDist L]


/-- Marked toll away from ℓ. -/
structure Marked (m : Modulation S) (q : Nat.Primes) (M : Mark S) (s : Split S q.val) : Prop where
  invar (α) {w} : w ∈ M.J q → w ∈ AbsGal.wild _ →
    ∀ g, mark (s.loc α w * g) = mark g
  extension (α) (g) (hg : m.b g ≠ 0) (B : ℕ) :
    ∃ H : Marker.Tag ι (Word L B), H.Valid ∧ H.Small M.l ∧
      (∀ w ∈ M.J q, H.Covers ((mark (s.loc α w * g)).tag B)) ∧
      ∀ w j, m.Positive q w j → m.b ((s.loc α w)⁻¹ * g) ≠ 0 →
        H.Cross ((mark ((s.loc α w)⁻¹ * g)).tag B)

end

variable [Annuli.Pricer] [LocalFld L] [IsUltrametricDist L]
variable {d : ι → ℕ} (mark : S → Marker (Shape d) L)
variable (m : Modulation S) (ℓ : ℕ) [Fact ℓ.Prime] (k : ℕ) (sharp : Bool)

/-- Price promise at ℓ. Allows post-isometric change for the localizations. -/
def Frames (c : ℕ) (s : Split S ℓ) : Prop :=
  ∃ fs : Finset (Annuli.Frame ℓ d L), (∀ f ∈ fs, f.Promise k sharp c) ∧
    ∀ α g, m.b g ≠ 0 →
      ∃ f ∈ fs, ∃ u : Annuli.Post d L, Isometry u ∧
        ∀ w ∈ AbsGal.upperPlus _ ((c:ℝ) - 1),
          mark (s.loc α w * g) = ⟨f.hidden u w, f.exposed u w⟩

structure Valid : Prop extends Basic mark where
  res : (resChar L).val = ℓ
  split : Split S ℓ
  frames (c) : m.toll ⟨ℓ, Fact.out⟩ = .ordinary c →
    Frames mark m ℓ k sharp c split
  ordinary (q : Nat.Primes) (c) : m.toll q = .ordinary c → q.val ≠ ℓ → Ordinary mark q c
  marked (q : Nat.Primes) (M : Mark S) : m.toll q = .marked M →
    ∀ s, Marked mark m q M s

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Marking
