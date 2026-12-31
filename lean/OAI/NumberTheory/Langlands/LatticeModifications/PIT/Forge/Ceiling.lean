module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Axis

/-!
# Backing fixed or arbitrary refinements
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT


namespace Forge

open Supply Filter

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
variable (p : Forge M) (θ : ℚ →+ Entry I D)

def Promises (s : Station I) (goal : ℚ → Motion M (p.n+1) → Prop)
    (E : I → Tokens) (k : I → ℕ) :=
  ∀ t, 0 < t → ∀ q, p.Slice s E k θ t q → goal t q

abbrev Licensed (e : Edict M D ι) :=
  p.Promises θ e.st (fun t => e.motion (θ t))

/-- Uniform backing. -/
structure Bright (e : Edict M D ι) : Prop where
  axis : p.Axis e.st θ
  license (E) : Reserve e.st E → ∀ k, Tendsto k e.st.U.f atTop → p.Licensed θ e E k

variable {p θ} {e : Edict M D ι}

theorem Bright.backs (h : p.Bright θ e) {k : I → ℕ} (g : Tendsto k e.st.U.f atTop) :
    p.Backs θ e :=
  ⟨h.axis,fun E u => ⟨k,g,fun k' g' _ => h.license E u k' g'⟩⟩

theorem Backs.licenses (h : p.Backs θ e) {E} (u : Reserve e.st E) :
    Slow e.st.U (p.Licensed θ e E) :=
  h.honors E u

end Forge

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
