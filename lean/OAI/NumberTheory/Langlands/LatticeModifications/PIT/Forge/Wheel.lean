module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterBasic

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rack
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.License
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Copy

/-!
# Wheels for constructing pencils
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT


namespace Forge

open Supply Filter

variable {I σ D ι : Type} {M : Machine I}

/-- A wheel issues capsules for each of several spokes. -/
abbrev Wheel (p : σ → Forge M) := ∀ a, (p a).Box

variable {p : σ → Forge M}

abbrev dims (p : σ → Forge M) := fun a => (p a).n

namespace Wheel

def atlas (x : Wheel p) : Atlas M (dims p) where
  origin := .unit _
  axis a := (x a).grid

/-- Year-local formula for all spokes. -/
theorem frame (x : Wheel p) (i j) :
    x.atlas.frame i j = ⟨.unit _ _, fun a => (x a i).frame ((p a).net.select i j)⟩ :=
  rfl

variable [AddCommGroup D]

structure Ok (x : Wheel p) (e : Edict M D ι) (θ : σ → ℚ →+ Entry I D) : Prop where
  deploy (a) : (p a).Deploy (θ a) e (x a)
  disj : Pairwise fun a b => ∀ᶠ i in e.st.U.f, Disjoint (x a i).foot (x b i).foot

def dye {R : M.Revision} (x : Wheel p) (f : ∀ i, Dye (M.R i) (R i))
    (q : ∀ a, (p a).Revision R) :
    Wheel (fun a => (p a).revise (q a)) :=
  fun a i => (x a i).dye (f i)

end Wheel

/-- Spoke and wheel licensing. -/
class WheelLaw : Prop where
  spoke {I : Type} {M : Machine I} {D ι : Type} [AddCommGroup D] {p : Forge M} {x : p.Box}
      {e : Edict M D ι} {θ} {r : Region M} :
    e.Basic → p.Deploy θ e x → (∀ᶠ i in e.st.U.f, r i ≤ e.region i) → x.grid.Licit e.loom θ r
  licit {I : Type} {M : Machine I} {D ι : Type} [AddCommGroup D]
      {σ : Type} {p : σ → Forge M} {x : Wheel p}
      {e : Edict M D ι} {θ} :
    e.Basic → x.Ok e θ → x.atlas.Licit e 0 θ ⊥

end Forge
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
