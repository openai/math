module

public import OAI.NumberTheory.Langlands.Search.Pulse
public import OAI.NumberTheory.Langlands.Search.Tile.PathTarget

/-! Units for packing calculations.

Using sampled pixels, variance is calibrated by an adjusted sigma `sd`,
a deterministic multiple of sigma. This allows exact calibration of
the sampled scan, at the price of a small discrepancy with the exact
witness and with the forecast cost.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile
open Wald Packing

variable {g n k : ℕ} {L : Type} [CompleteLattice L] [Ranked L]

def sigmaRatio (g n : ℕ) : ℝ :=
  Real.sqrt (second g n * (g + 3).factorial / 2)

def sd (p : Cfg g n) : ℝ := p.σ * sigmaRatio g n

def forecastRatio (g n : ℕ) : ℝ :=
  sigmaRatio g n * (2 / (g + 3 : ℝ)) * (mean g n / second g n)

lemma forecastRatio_eq (p : Cfg g n) (hc : 0 < p.c) :
    p.Λ * forecastRatio g n = T g n * sd p * (mean g n / second g n) := by
  have hm : p.m * (2 / (g + 3 : ℝ)) = p.σ ^ 2 := by rw [p.σ_sq hc]; ring
  rw [Cfg.Λ, forecastRatio, sd]
  calc
    _ = T g n * (p.m * (2 / (g+3 : ℝ))) / p.σ * sigmaRatio g n *
        (mean g n / second g n) := by ring
    _ = _ := by
      rw [hm, mul_div_assoc, sq, mul_div_cancel_right₀ _ (p.σ_pos hc).ne']
      ring

lemma Fine.sd_pos (hf : Fine g n) (p : Cfg g n) (hc : 0 < p.c) : 0 < sd p := by
  rw [sd, sigmaRatio]
  have := hf.second_pos
  have := p.σ_pos hc
  have := Nat.factorial_pos (g+3)
  positivity

namespace Kits

variable {K : Kits g n k} {w : World g n L} {p : Cfg g n}

lemma Tuned.sd_sq (h : K.Tuned w p) (hf : Fine g n) :
    sd p ^ 2 = second g n * K.volume := by
  have := hf.second_pos
  have := Nat.factorial_pos (g+2)
  rw [sd, mul_pow, sigmaRatio, Real.sq_sqrt (by positivity), p.σ_sq h.c_pos, h.m,
    show g+3 = (g+2)+1 from rfl, Nat.factorial_succ (g+2)]
  have : (↑g+2+1 : ℝ) = g+3 := by ring
  push_cast
  rw [this]
  field_simp

lemma Tuned.gain (h : K.Tuned w p) (hf : Fine g n) :
    K.gain L = 1 / (Fintype.card (Factor g n) * den L * sd p ^ 2) := by
  rw [Kits.gain, h.sd_sq hf, sand, Fintype.card_prod, Nat.cast_mul]
  have := h.toOK.unit_pos
  have := h.world.den_pos
  have := hf.second_pos
  have := h.toOK.volume_pos
  field_simp
  linarith only [K.unit_mul_card]

lemma OK.width_gain (h : K.OK w) :
    K.gain L * (den L * K.unit) = sand g n :=
  div_mul_cancel₀ _ (mul_pos h.world.den_pos h.unit_pos).ne'

lemma OK.gain_pos (h : K.OK w) (hf : Fine g n) : 0 < K.gain L :=
  div_pos hf.sand_pos (mul_pos h.world.den_pos h.unit_pos)

variable (K p)

/-- Required covariance profile against a test/witness reading. -/
def load (b : ℝ) (F : Score L) (q : Query g n L) : ℝ :=
  (Score.ind q.2).pair F * K.gain L * (b * sd p)

variable {r : Run g n k} {S : Type} [CompleteLattice S] [Ranked S]

variable (w)

/-- Reading probe law. -/
structure Reading (H : Score L → Score S)
    (c : Query g n L → ℝ → S) (B : Book r) (l : r.Leaf) (b : ℝ) (F : Score L)
    (D : Probe S ((K.leaves w B).path l)) : Prop extends BoardLaw D where
  capture : Captures c D.grid
  high (t) : D.grid.cut (D.high (p.Λ * b * t)) = (H F).ge t
  profile (i) : (D.query i).cov D.extra = K.load p b F i.val
  variance : D.extra.cov D.extra = b ^ 2 * (F.pair F / den L)

/-- Availability of joint probes for arbitrary extra readings. -/
def CanRead (H : Score L → Score S) (c : Query g n L → ℝ → S) : Prop :=
  ∀ {r : Run g n k} (B : Book r) (l : r.Leaf) (b) (F : Score L), 0 < b → F.L2 →
    ∃ D, K.Reading w p H c B l b F D

end Kits
end OAI.NumberTheory.Langlands.Search.Tile
