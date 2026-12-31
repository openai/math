module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Canonical
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.X
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Window
public import OAI.NumberTheory.Langlands.UOpsRoots

/-! Formal consequences of a preliminary existence of matching. -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

namespace Forward

open _root_.Filter

variable [Stabilizers K] {n : ℕ}

def MatchesX (π : UCusp F n) (x : URep.Class (ZF K ι)) : Prop :=
  ∀ᶠ v in cofinite, ∀ f ∈ frobs K ι v, x.roots f = π.satake v

/-- Preliminary existence input, for one field and embedding. -/
def HasMatches : Prop :=
  ∀ {n} [NeZero n] (π : UCusp F n), ∃ x : URep.Class (ZF K ι),
    MatchesX K ι π x ∧ x.Simple ∧ x.dim = n

open URep.Class

variable {K ι} {π : UCusp F n} {x : URep.Class (ZF K ι)}

theorem MatchesX.dual (hx : MatchesX K ι π x) : Matches K ι π x.dual := by
  filter_upwards [hx] with v hv f hf
  rw [roots_dual, ← roots_inv, inv_inv, hv f hf]

theorem Matches.asX (hx : Matches K ι π x) : MatchesX K ι π x.dual := by
  filter_upwards [hx] with v hv f hf
  rw [roots_dual, ← roots_inv, hv f hf]

variable [PrimeDistribution K]

theorem MatchesX.unique_degree (hx : MatchesX K ι π x) (y : URep.Class (ZF K ι))
    (hy : ∀ᶠ v in degreeOne F, ∀ f ∈ frobs K ι v, y.roots f = π.satake v) :
    y = x := by
  apply urep_eq_of_frobs
  filter_upwards [hy, hx.filter_mono degreeOne_le_cofinite] with v hy hx f hf
  rw [← sum_roots, ← sum_roots, hy f hf, hx f hf]

theorem MatchesX.unique (hx : MatchesX K ι π x) {y : URep.Class (ZF K ι)}
    (hy : MatchesX K ι π y) : x = y :=
  hy.unique_degree x (hx.filter_mono degreeOne_le_cofinite)

attribute [local instance] canonical

theorem HasMatches.canonical_x [NeZero n] (h : HasMatches K ι) (π : UCusp F n) :
    MatchesX K ι π (xRep K ι π) ∧ (xRep K ι π).Simple ∧ (xRep K ι π).dim = n := by
  obtain ⟨x, hx, hs, hd⟩ := h π
  have hc : MatchesX K ι π (xRep K ι π) :=
    (matches_canonical K ι π ⟨_, hx.dual⟩).asX
  rw [hc.unique hx]
  exact ⟨hx, hs, hd⟩

end Forward
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
