module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Toll

/-!
# Geometric tests: toll-side conditions involving probe data
-/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
namespace ProbeData

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ} {S : OpenSubgroup (AbsGal ℚ)}
variable (d : ProbeData ι S)

structure Ordinary (m : Modulation S) (q : Nat.Primes) (c : ℕ) : Prop
    extends m.Ordinary ℓ q c where
  fixed (α) {w} (hw : w ∈ cutoff q c) : d.Invar ⟨_, mem α hw⟩
  away : q.val ≠ ℓ → ∀ α {w} (hw : w ∈ cutoff q c) i,
    (d.V i).ρ ⟨_, mem α hw⟩ = 1

/-- Width bound: dimension of span of tuples of operators. -/
def Width {T : Type} (h : T → S) (l : ℕ) : Prop :=
  Module.finrank (QpBar ℓ) (Submodule.span (QpBar ℓ)
    (Set.range fun w i => (d.V i).ρ (h w))) ≤ l

/-- Forward and reverse transition incidence. -/
def Transition (g h : S) : Prop :=
  d.Incidence g (h * g) (fun i => ι ((d.V i).char h)) ∧
  d.Incidence (h * g) g (fun i => ι ((d.V i).char h⁻¹))

structure Marked (m : Modulation S) (q : Nat.Primes) (M : Mark S) : Prop
    extends m.Marked ℓ q M where
  fixed (α) {w} : w ∈ M.J q → d.Invar (split.loc α w)
  wild (α) {w} : w ∈ M.J q → w ∈ AbsGal.wild ℚ_[q.val] →
    ∀ i, (d.V i).ρ (split.loc α w) = 1
  char_J (α) {w} : w ∈ M.J q → ∀ i, (d.V i).char (split.loc α w) = (d.V i).dim
  width (α) : d.Width (fun w : M.J q => split.loc α w) M.l
  transition (α) {w j g} : m.Positive q w j → m.Both g (split.loc α w) →
    d.Transition g (split.loc α w)

/-- Valid modulation for probe data `d`, meeting a given threshold at ℓ. -/
structure Test (m : Modulation S) (threshold : ℕ) : Prop extends basic : m.Basic where
  ordinary (q c) : m.toll q = .ordinary c → d.Ordinary m q c
  marked (q M) : m.toll q = .marked M → d.Marked m q M
  high {q c} : m.toll q = .ordinary c → q.val = ℓ → threshold ≤ c

variable {d} {m : Modulation S} {threshold : ℕ}

lemma Test.good (h : d.Test m threshold) : m.Good ℓ where
  basic := h.basic
  ordinary q c eq := (h.ordinary q c eq).toOrdinary
  marked q M eq := (h.marked q M eq).toMarked

end ProbeData
end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
