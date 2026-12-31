module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.Test

/-!
# Ordinary resonance

The geometric half of the cancellation of large auxiliary conductors.
For nonzero ordinary toll `c`, choose `w` in the last upper group where a
twisting character acts nontrivially. Real-part modulation then satisfies
a cosine equation under shifting by `w`, with all other data fixed.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open Filter

/-- Last upper group at charge c (for c=0, inertia). -/
def last (q : Nat.Primes) (c : ℕ) := AbsGal.upper ℚ_[q.val] ((c : ℝ)-1)

lemma cutoff_le_last (q : Nat.Primes) (c : ℕ) : cutoff q c ≤ last q c :=
  AbsGal.upperPlus_le_upper ..

lemma last_zero (q : Nat.Primes) : last q 0 = AbsGal.inertia ℚ_[q.val] :=
  AbsGal.upper_of_nonpos _ (by simp)

/-- Eigen-equation for sum of left shift and inverse left shift. -/
def Cosine {G E : Type} [Group G] [Add E] [SMul ℝ E] (f : G → E) (h : G) (z : ℝ) : Prop :=
  ∀ g, f (h*g) + f (h⁻¹*g) = z • f g

namespace ProbeData

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ} {S : OpenSubgroup (AbsGal ℚ)}
variable (d : ProbeData ι S)

/-- Tameness required of inputs for manufacturing ordinary resonant tests.
At ℓ the representation condition itself is vacuous! -/
structure Fit (U : OpenSubgroup S) (q : Nat.Primes) (c : ℕ) : Prop where
  mem (α : ClosureHom ℚ ℚ_[q.val]) {w} : w ∈ last q c → α.galMap w ∈ S
  small (α) {w} (hw : w ∈ last q c) : (⟨_, mem α hw⟩ : S) ∈ U
  away : q.val ≠ ℓ → ∀ α {w} (hw : w ∈ last q c) i, (d.V i).ρ ⟨_, mem α hw⟩ = 1

structure Fittable : Prop where
  cofinite (U : OpenSubgroup S) : ∀ᶠ q in cofinite, d.Fit U q 0
  high (U : OpenSubgroup S) (q : Nat.Primes) : ∀ᶠ c in atTop, d.Fit U q c

/-- Resonance at a charged prime. -/
def Resonant (m : Modulation S) (q : Nat.Primes) (c : ℕ) : Prop :=
  ∃ w ∈ last q c, ∃ z : ℝ, z ≠ 2 ∧
    ∀ α : ClosureHom ℚ ℚ_[q.val], ∃ h : S,
      α.galMap w = h ∧ d.Invar h ∧ Cosine m.b h z

/-- Ready for cancellation given a threshold function at all primes. -/
structure Prepared (m : Modulation S) (N : Nat.Primes → ℕ) : Prop
    extends d.Test m (N ⟨ℓ, Fact.out⟩) where
  large (q c) : m.toll q = .ordinary c → c ≠ 0 → N q ≤ c
  resonant (q c) : m.toll q = .ordinary c → c ≠ 0 → d.Resonant m q c

end ProbeData
end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
