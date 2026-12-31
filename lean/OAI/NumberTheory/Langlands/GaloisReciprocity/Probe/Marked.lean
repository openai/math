module

public import OAI.NumberTheory.Langlands.LocalFieldDegree
public import OAI.NumberTheory.Langlands.PadicLocalField
public import OAI.NumberTheory.Langlands.PrimeFact
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Initial

/-!
# Toll validity (marking)

Inertia subgroup `J` and two-color transition data. Positive *geometric*
degree. Fixed `J` can simplify pricing and conductor formulas.
-/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

variable {S : OpenSubgroup (AbsGal ℚ)}

/-- Inertia subgroup preserving the marking. Independent of prolongation for valid
marks. -/
def Mark.J (M : Mark S) (q : Nat.Primes) : Subgroup (Gp q.val) :=
  let α := ClosureHom.of (algebraMap ℚ ℚ_[q.val])
  AbsGal.inertia ℚ_[q.val] ⊓ M.N.toSubgroup.comap α.galMap.toMonoidHom

namespace Mark

lemma J_le (M : Mark S) (q : Nat.Primes) : M.J q ≤ AbsGal.inertia ℚ_[q.val] := inf_le_left

lemma J_open (M : Mark S) (q : Nat.Primes) :
    IsOpen ((M.J q).subgroupOf (AbsGal.inertia ℚ_[q.val]) : Set (AbsGal.inertia ℚ_[q.val])) := by
  let α := ClosureHom.of (algebraMap ℚ ℚ_[q.val])
  convert M.N.isOpen.preimage (α.galMap.continuous.comp continuous_subtype_val) using 1
  ext w
  exact and_iff_right w.property

variable {M : Mark S}

lemma Basic.J_normal (h : M.Basic) (q : Nat.Primes) : (M.J q).Normal := by
  have := h.normal
  unfold J
  dsimp only
  infer_instance

lemma Basic.mem_J (h : M.Basic) (q : Nat.Primes) (α : ClosureHom ℚ ℚ_[q.val]) (w) :
    w ∈ M.J q ↔ w ∈ AbsGal.inertia ℚ_[q.val] ∧ α.galMap w ∈ M.N := by
  let α₀ := ClosureHom.of (algebraMap ℚ ℚ_[q.val])
  obtain ⟨σ, rfl⟩ := α₀.exists_auto α (Subsingleton.elim ..)
  rw [ClosureHom.comp_galMap_apply, ClosureHom.auto_galMap_apply]
  change (_ ∧ α₀.galMap w ∈ M.N) ↔ _
  apply and_congr_right fun _ => ⟨fun hh => h.normal.conj_mem' _ hh _, fun hh => ?_⟩
  simpa [← mul_assoc] using h.normal.conj_mem _ hh σ

end Mark

namespace Modulation

variable (m : Modulation S)

/-- Occupancy at both a color and its translate. -/
def Both (g h : S) : Prop := m.b g ≠ 0 ∧ m.b (h * g) ≠ 0

/-- Positive degree in range for the pulse window. -/
structure Positive (q : Nat.Primes) (w : Gp q.val) (j : ℕ) : Prop where
  degree : (AbsGal.degree ℚ_[q.val] w).toAdd = -(j : ZHat)
  pos : 0 < j
  log_le : j * Real.log q.val ≤ m.D

/-- Marked toll validity for modulation (before probe-data conditions). -/
structure Marked (ℓ : ℕ) (q : Nat.Primes) (M : Mark S) : Prop extends M.Basic where
  away : q.val ≠ ℓ
  split : Split S q.val
  invar (α) {w} : w ∈ M.J q → m.Invar (split.loc α w)
  inertia (α) {w g} : w ∈ AbsGal.inertia ℚ_[q.val] →
    m.Both g (split.loc α w) → w ∈ M.J q
  jump (α) {w j g} : m.Positive q w j → m.Both g (split.loc α w) →
    j = M.n ∧ (q.val : ℝ)^j ≤ M.tax g ∧
    (m.b (split.loc α w * g) < 0 ↔ m.b g < 0)

end Modulation
end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
