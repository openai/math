module

public import OAI.NumberTheory.Langlands.LatticeModifications.Roll.Rein
public import OAI.NumberTheory.Langlands.LatticeModifications.Feeds
import OAI.NumberTheory.Langlands.LatticeModifications.Narrow

/-!
# Feeding along a rein

Version of an emission/launch argument, with zigzags handled by
`Roll.Cable` and `Roll.Rein`. Extraction of the resulting motion is via
the feed API.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Lab DG Probe _root_.CategoryTheory _root_.Filter

variable {ι σ : Type} [Fintype σ] {d : σ → ℕ}
variable {L : Lab ι} {V : Venue L} {s : Stencil σ ι}
variable {G H : Graph} {g : G.Rep V.C.Obj} {A : Heart}
variable {R : Roll G (Line ℚ d) A.C} {S : Roll H (Line ℚ d) A.C} {a : ℝ}

namespace Lab.Venue.Feeds

variable (h : V.Feeds g s R a)
include h

-- As in Light.Shines.scan.
set_option backward.isDefEq.lazyProjDelta false in
lemma crisp [MintLaw] [PricingAPI] [PrismLaw] {b}
    (v : V.P.Bench b) (c : s.Covers L) (high : R.High) :
    R.Crisp g (probeHigh d) := by
  have y := A.master.toGood
  obtain ⟨j,k,⟨p⟩⟩ := h.feeds_one y
  change (R.post _).Frame (g.post j.view) at p
  have lit := Light.lit p y.metal high
  exact {
    high
    eq := fun e => (k.shines v).detect y.metal c (lit _) (lit _)
      (show ∀ᶠ t in probeHigh d, _ from e.mono (fun t z => z (p.flash t)))
    iso := fun e => (k.shines v).iso y.metal c (lit _) (lit _) _
      (show ∀ᶠ t in probeHigh d, _ from e.mono (fun t z => z (p.flash t)))
  }

lemma ride {v : H.Obj → G.Obj} {w : Roll.Rein S R v} (p : w.Ride g) :
    V.Feeds p.rep s S a where
  pos := h.pos
  feeds y := by
    obtain ⟨j,k,⟨b⟩⟩ := h.feeds y
    exact ⟨j,k,⟨p.frame (V := j.view) b⟩⟩

end Lab.Venue.Feeds
end OAI.NumberTheory.Langlands.LatticeModifications
