module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.IVHSParam
public import OAI.NumberTheory.Transcendence.MumfordTate.H.IVHSLifts
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import OAI.NumberTheory.Transcendence.Geo.Along.Betti
public import OAI.NumberTheory.Transcendence.Lefschetz.ProbeB
public import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSDefs

/-!
# Test of variation along a line (interface)

Given a smooth projective family on a marked affine line chart and a
Betti marking from classes on the total space over a neighborhood,
consider on the fixed marking space the family of Hodge flags.
Then this family is horizontal; if its derivative vanishes then
all the Hodge classes on the central fiber (coherent cohomology
groups of forms, **not** just rational Hodge classes) lift
cohomologically to forms from the total space, restricted to the fiber.

Here the test accepts the absolute (single-fiber) Hodge filtration as a
parameter. We'll instantiate with the Deligne theory.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.IVHS

open AlgebraicGeometry CategoryTheory

open VHS Filter Topology

/-- Input filtration for each fiber. -/
abbrev SingleFil :=
  (Y : SchFT ℂ) → (n : ℤ) → Fil ((Cell.single Y).HB (Sp.pt (.id ℂ)) ℂ n)

section

variable {P : Param} {X : SchFT P.R} {U : Set ℂ} {n : ℤ}
  {z : ℂ} {Y : SchFT ℂ}

/-- Restriction of a class on the total space over U to one of the fibers. -/
def evalFiber (h : ∀ w ∈ U, P.Good w) (hz : z ∈ U)
    (c : SFT.Cart (Sp.map (P.ev z (h z hz))) Y X) :
    (Cell.single X).probeB (P.probe U h) ℂ n →ₗ[ℂ] (Cell.single Y).HB (Sp.pt (.id ℂ)) ℂ n :=
  (Cell.Along.singleCart c).pullB ℂ n (by simp) ∘ₗ
    (Cell.single X).evB ℂ n (P.probe U h) ⟨z, hz⟩ (P.probe_apply U h ⟨z, hz⟩)

/-- Correct marking and flag at a fiber. -/
structure Marked (ϕ : SingleFil) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (h : ∀ w ∈ U, P.Good w)
    (b : V →ₗ[ℂ] (Cell.single X).probeB (P.probe U h) ℂ n)
    (F : Fil V)
    (hz : z ∈ U) (c : SFT.Cart (Sp.map (P.ev z (h z hz))) Y X) : Prop where
  bijective : Function.Bijective (evalFiber h hz c ∘ₗ b)
  flag (p : ℤ) (v : V) : v ∈ F p ↔ evalFiber h hz c (b v) ∈ ϕ Y n p

lemma evalFiber_apply (h : ∀ w ∈ U, P.Good w) (hz : z ∈ U)
    (c : SFT.Cart (Sp.map (P.ev z (h z hz))) Y X)
    (b : (Cell.single X).probeB (P.probe U h) ℂ n) :
    evalFiber h hz c b =
      (Cell.Along.singleCart c).pullB ℂ n (by simp)
        ((Cell.single X).evB ℂ n (P.probe U h) ⟨z, hz⟩ (P.probe_apply U h ⟨z, hz⟩) b) := rfl

end

/-- The line test. The marking need only be defined on a neighborhood. -/
structure LineVariation.{u} (ϕ : SingleFil) : Prop where
  test {P : Param} {X : SchFT P.R} (sm : Smooth X.π) (pr : IsProjective X.π)
    {n : ℤ} {U : Set ℂ} (nb : U ∈ 𝓝 (0 : ℂ)) (h : ∀ z ∈ U, P.Good z)
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (b : V →ₗ[ℂ] (Cell.single X).probeB (P.probe U h) ℂ n)
    (F : ℂ → Fil V)
    {Y : SchFT ℂ} (c : SFT.Cart (Sp.map (P.ev 0 P.good_zero)) Y X)
    (cen : Marked ϕ h b (F 0) (mem_of_mem_nhds nb) c)
    (near : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ hz : z ∈ U, ∃ (Y' : SchFT ℂ)
      (c' : SFT.Cart (Sp.map (P.ev z (h z hz))) Y' X),
      Marked ϕ h b (F z) hz c') :
    Horizontal F 0 ∧ (1 ∈ invisible F 0 → LiftsForms n (Param.incl c))

end OAI.NumberTheory.Transcendence.MumfordTate.H.IVHS
