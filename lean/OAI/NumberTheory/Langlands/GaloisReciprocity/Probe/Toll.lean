module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Marked
public import OAI.NumberTheory.Langlands.AbsGal.Abs

/-!
# Toll validity (ordinary)
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

/-- Absolute ramification group cutoff: the + side of the last allowed break. -/
def cutoff (q : Nat.Primes) (c : ℕ) : Subgroup (Gp q.val) :=
  AbsGal.upperPlus ℚ_[q.val] ((c : ℝ) - 1)

variable (q : Nat.Primes)

lemma cutoff_zero : cutoff q 0 = AbsGal.inertia ℚ_[q.val] :=
  AbsGal.upperPlus_of_neg _ (by simp)

lemma cutoff_le (c : ℕ) : cutoff q c ≤ AbsGal.inertia ℚ_[q.val] :=
  AbsGal.upperPlus_le_inertia ..

instance (c : ℕ) : (cutoff q c).Normal := by unfold cutoff; infer_instance

variable {S : OpenSubgroup (AbsGal ℚ)}

namespace Modulation

/-- Ordinary toll validity for modulation (before probe-data conditions). -/
structure Ordinary (m : Modulation S) (ℓ : ℕ) (q : Nat.Primes) (c : ℕ) : Prop where
  ne_one : c ≠ 1
  zero : c = 0 → m.D < Real.log q.val ∧ q.val ≠ ℓ
  mem (α : ClosureHom ℚ ℚ_[q.val]) {w} (hw : w ∈ cutoff q c) : α.galMap w ∈ S
  invar (α : ClosureHom ℚ ℚ_[q.val]) {w} (hw : w ∈ cutoff q c) :
    m.Invar ⟨_, mem α hw⟩

/-- Modulation is valid (before probe-data conditions). -/
structure Good (m : Modulation S) (ℓ : ℕ) : Prop extends basic : m.Basic where
  ordinary (q c) : m.toll q = .ordinary c → m.Ordinary ℓ q c
  marked (q M) : m.toll q = .marked M → m.Marked ℓ q M

end Modulation
end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
