module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Manufacture
public import OAI.NumberTheory.Langlands.LatticeModifications.Rewind

/-!
# From wheels to rulers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT


namespace Forge
open Probe Filter

variable {I : Type} {M : Machine I} {σ : Type} [Finite σ]
variable {D : Type} [AddCommGroup D] {p : σ → Forge M}

namespace Wheel

def reel (x : Wheel p) : Emission.Reel M (Line ℚ (dims p)) where
  packet l := x.atlas.box l.level
  map f := x.atlas.arrow f

def ruler (x : Wheel p) (θ : σ → ℚ →+ Entry I D) : Ruler M D (Line ℚ (dims p)) where
  reel := x.reel
  tag l := Atlas.tag 0 θ l.level

end Wheel

/-- Public output of wheel construction and horizontal painting. -/
class DialLaw : Prop where
  calibrated {I : Type} {M : Machine I} {σ : Type} [Finite σ]
    {D ι : Type} [AddCommGroup D] {p : σ → Forge M}
    {x : Wheel p} {e : Edict M D ι} {θ} :
    x.Ok e θ → e.Basic → (x.ruler θ).Calibrated e (e.stencil 0 θ)
  uses {I : Type} {M : Machine I} {σ : Type} [Finite σ]
    {D ι : Type} [AddCommGroup D] {p : σ → Forge M}
    {x : Wheel p} {e : Edict M D ι} {θ} :
    x.Ok e θ → e.Basic →
    open _root_.CategoryTheory in
    ∀ {a b} (f : a ⟶ b), (x.reel.map f).Uses e.st.U ⊥
  twin {I : Type} {M : Machine I} {σ : Type} [Finite σ]
    {D ι : Type} [AddCommGroup D] {p : σ → Forge M}
    {x : Wheel p} {e : Edict M D ι} {θ} :
    x.Ok e θ → e.Basic →
    {R : M.Revision} → (q : Revisions p R) →
    (∀ᶠ i in e.st.U.f, (M.R i).Covers (R i) (e.st.K i).tokens) →
    x.reel.Twin e.st.U (x.dye (pastels M R) q).reel

end Forge
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
