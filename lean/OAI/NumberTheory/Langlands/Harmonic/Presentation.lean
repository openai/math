module

public import OAI.NumberTheory.Langlands.Harmonic.CohomBase
public import OAI.NumberTheory.Langlands.Arena.Relations

/-!
# Quadratic presentation input
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open Arena PTensor FundamentalCurve.Context CategoryTheory

variable {K : Type} [Group K] [TopologicalSpace K]
  (H : Harmonic K)
  {n m : ℕ}
  {M N : Cutoff}

/-- Existence of a one-dimensional subrepresentation (ring:mass gives much more). -/
def HasLine : Prop :=
  ∃ v : H, v ≠ 0 ∧ ∀ z, ∃ c : ℂ, H.ρ z v = c • v

lemma HasLine.nontrivial {H : Harmonic K} (h : H.HasLine) : Nontrivial H :=
  let ⟨v,hv,_⟩ := h; ⟨v,0,hv⟩

/-- Split exact presentation with equivariance for all invertible context changes. -/
def Presented : Prop :=
  ∀ N n, ∃ T : Presentation (H.toR N n), T.Graded ∧
    ∀ (s : free (TimeGroup K) n ⟶ free (TimeGroup K) n),
      Function.Bijective (fun i : Fin n => (s.label i).leg) →
        T.Comm (H.pullB le_rfl s) (H.pullR s)

end OAI.NumberTheory.Langlands.Harmonic
