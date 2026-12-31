module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Farm

/-!
# High segments

Additional segment API for the rational desk. Uses wide tickets.
At a sufficiently high position, we get tight literal width with
a single layer charge at the cost of wider markers. Intended for
tails in full tests only.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open NumberField MT Chain
open Real hiding Angle

/-- Extra parameters for a high segment. `t`: digits to clear in
marker; `bits`: binary digits to cover one prime digit;
`b`: pad digits used for the wide marker; `w`: padding width. -/
structure Peak (W : Web) extends Farm W Q where
  t : ℕ
  bits : ℕ
  b : ℕ
  w : ℝ
  r : ℝ
  I : Band Q.G
  f : ℝ

namespace Peak

variable {W : Web} (P : Peak W)

/-- Lowest position. -/
def base := 4 * P.k * P.t

def q := P.t * W.L

/-- Wide marker temperature. -/
def light := 100 * P.k ^ 3 * P.H

/-- Guard temperature for moments. -/
def shield := 1000 * (2 / gap P.X) * P.H

def padFee := P.f + P.X⁻¹ ^ 100 * bill W Q P.light P.b
def per (h) := Q.d * chi W.δ h / P.U
def pieceFee := 4 * P.k * P.per P.shield + P.per P.H
def bitFee := P.padFee + P.X ^ 5000 * P.pieceFee
def loss := layerLoss P.X W Q P.H + P.bits * P.bitFee

structure Valid : Prop extends P.toFarm.Open where
  k_ge : 1000 ≤ P.k
  high : P.S.High
  reps : Reps Q W.p 1 P.w
  pad : Reps Q W.p P.b P.w
  digits : P.b ≤ P.t
  bits : (W.p:ℕ) ≤ 2^P.bits
  r_pos : 0 < P.r
  small : P.J ≤ Slots.radial P.r (2*P.r)
  wide : Slots.radial (P.r / (10^6*(P.k:ℝ))) (6*P.r) ≤ P.I
  span : P.I.span ≤ P.b * W.L
  quote : Quote (P.S.box P.I 1 P.light) (P.q + 1 + P.u) P.f
  w_ge : 100 ≤ P.w
  gate_w : 36 * log P.U ≤ P.w
  k_w : 4*(P.k:ℝ)+1 ≤ exp P.w
  bit_w : (P.bits:ℝ) ≤ P.w
  gap : 100 * P.w ≤ P.q
  cap : 4 * P.k * (P.q + 4 * P.w) + 3 * P.w ≤ P.U

def API : Prop :=
  ∀ {W} [FineWeb W], ∀ P : Peak W, P.Valid →
    ∀ j, P.base ≤ j →
      P.toFarm.Plan j (j+1) (j * W.L + 6 * P.w + P.u) P.loss

end Peak
end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
