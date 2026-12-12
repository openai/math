module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.Cochar
public import OAI.NumberTheory.Transcendence.Eff.MatrixDefs
public import OAI.NumberTheory.Transcendence.Eff.RealDefs
public import OAI.NumberTheory.Transcendence.Arith.Galois

/-! # Listing the Galois orbit of cocharacter data

`IsOrbit μ l` says `l` parametrizes the orbit of the *datum itself*, not
just of the represented cocharacter. Repetitions are allowed.
`OrbitAlgorithm` finds such a family.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J
open Matrix Effective

variable {n : Type} [DecidableEq n] [Fintype n]

def IsOrbit (μ : Cochar n qbar) {ι : Type} (l : ι → Cochar n qbar) : Prop :=
  Set.range l = Set.range (fun σ : GQ => μ.map σ.toRingHom)

/-- Effective listing. -/
class OrbitAlgorithm : Prop where
  can : Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n],
    finData n ⟶ₑ INPUT μ : Cochar n qbar,
      SOME r : ℕ, getE r ∧ₑ FIND l : Fin r → Cochar n qbar, IsOrbit μ l)

namespace IsOrbit

variable {μ : Cochar n qbar} {ι : Type} {l : ι → Cochar n qbar} (hl : IsOrbit μ l)
include hl

lemma exists_index (σ : GQ) : ∃ i, l i = μ.map σ.toRingHom :=
  show _ ∈ Set.range l from hl.symm ▸ Set.mem_range_self σ

lemma exists_conj (i : ι) : ∃ σ : GQ, μ.map σ.toRingHom = l i :=
  show _ ∈ Set.range (fun σ : GQ => μ.map σ.toRingHom) from hl ▸ Set.mem_range_self i

lemma weights (i : ι) : (l i).1 = μ.1 := by
  obtain ⟨σ, hσ⟩ := hl.exists_conj i
  rw [← hσ]; rfl

lemma mem_range : μ ∈ Set.range l := hl.exists_index 1

lemma nonempty : Nonempty ι := ⟨hl.mem_range.choose⟩

end IsOrbit

namespace Cochar

variable (μ : Cochar n qbar)

open Filter Topology in
lemma locallyConstant : IsLocallyConstant (fun σ : GQ => μ.map σ.toRingHom) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  have h : ∀ᶠ τ : GQ in 𝓝 σ, ∀ i j, τ (μ.2.val i j) = σ (μ.2.val i j) :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
      eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic _) σ
  exact h.mono fun _ ht => Prod.ext rfl (Units.ext (Matrix.ext ht))

lemma orbit_finite : (Set.range (fun σ : GQ => μ.map σ.toRingHom)).Finite :=
  μ.locallyConstant.range_finite

lemma exists_isOrbit : ∃ r, ∃ l : Fin r → Cochar n qbar, IsOrbit μ l := by
  let S := Set.range (fun σ : GQ => μ.map σ.toRingHom)
  let : Fintype S := μ.orbit_finite.fintype
  let e := (Fintype.equivFin S).symm
  refine ⟨_, Subtype.val ∘ e, ?_⟩
  change Set.range (Subtype.val ∘ e) = S
  simp [Set.range_comp]

end Cochar

end OAI.NumberTheory.Transcendence.MumfordTate.J
