module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Desk

/-!
# The pulse construction target

To prove a pressure estimate (`Estimate`), it suffices to have
an activating, polarized segment with the following parameters.
The pulse construction is to deliver these.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open ArithmeticIntersections

open NumberField

variable {W : Web} {K : GField}

/--
Delivery for estimate on n-digit tile, tested prefix r,
allowed price error k² E / total weight.

* Pulse precision a; paid precision b. In prefix mode a=r,
  b=n. In full mode r=n, a=b (can be much larger than n).
* Pulse output, tile literal, and fresh k digits at any target
  prime all fit in log width w. One may take their sum or signed
  sum; the digits through b with a small surcharge `e` will
  distinguish the exact result by all-archimedean smallness.
* Combining the pulse loss with the surcharge, even net of
  half a ramp gain, must be strictly within the price error.
-/
def Delivery (S : Desk W K) (J : Band K.G) (H : ℝ) (k n r : ℕ) (E : ℝ) : Prop :=
  ∃ (a b e : ℕ) (w loss : ℝ),
    ((a = r ∧ b = n) ∨ (a = b ∧ r = n ∧ r ≤ a)) ∧
    Segment (S.ramp J k H) H 0 a w loss ∧
    Fits (OKMod.rep : Word K W.p n → 𝓞 K) w ∧
    (∀ i, Fits (OKMod.rep : Word K (S.p i) k → 𝓞 K) w) ∧
    w + 2 ≤ (b + e : ℝ) * W.L ∧
    loss + bill W K H e < J.mass * k * H / 2 + k^2 * E / W.c

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
