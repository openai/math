module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Texture

/-!
# Frame estimate

Squared-norm bound for the centered pressure response of a frame,
charging also a defect of opposition. Core interface shared between
Papers 7 and 8.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Analysis.Langlands

open Logic.Langlands.Pulse

section

variable [Scope] [Clock]

variable {A : ∀ [Tick], Alphabet}

structure Drum.Good (D : ∀ [Tick], Drum A) : Prop where
  amp : Often (0 ≤ D.amp)
  size : Moderate base (glim D.f)

variable {D : ∀ [Tick], Drum A} {L : ∀ [Tick], Mill} {s : Side}
  {J : Type}

/-- Calibration hypotheses for the whole roster, at error ≤ `ε` in ink units. -/
def Texture.Calibrated (T : ∀ [Tick], Texture L D s J) (r : ∀ [Tick], Roster)
    (ε : HR) : Prop :=
  Often T.Size ∧
    ∃ P : ∀ [Tick], Palette D s J,
      Often (∀ i, P.Calibrates T (r.band i)) ∧
      ink (D.amp ^ 2 * P.error) ≤ ε ∧
      Moderate base (glim (D.level P.panel.rear)) ∧
      Negligible base (glim (fun [Tick] => (Nat.card P.colors : ℝ)) ^ 2 / rate)

/-- Estimates for a response. The translated excess power and half the
opposition defect together are bounded by the frame penalty. -/
structure ProfileBound {S : ∀ [Tick], Static} {X : ∀ [Tick], Screen S}
    (D : ∀ [Tick], Drum A) (C : ∀ [Tick], Climate S)
    (a : ℕ) (z : ∀ [Tick], X.Flag A) (penalty : HR) : Prop where
  tame : Tame z
  full : dot z (X.play (D.full C)) = a * ink D.f - ink D.l
  cold : dot z (X.play (D.cold C)) = ink D.l - a * ink D.f
  defect :
    gap2 (D.center C a z) 0 +
      gap2 (D.center C a z + X.play (D.low C)) 0 / 2 ≤ ink D.l + penalty

end

class FrameAPI : Prop where
  frame {I : Type} [Fintype I] [Nonempty I] [Scope] [Clock]
      {M : ∀ [Tick], Mill} {B : ∀ [Tick], Alphabet} {W : ∀ [Tick], Drum B}
      (hw : Drum.Good W) (works : Often M.Works)
      {C : ∀ [Tick], Climate M.S} (hc : Often C.Valid)
      {t : Side} (T : ∀ [Tick], Texture M W t I) (r : ∀ [Tick], Roster)
      (ready : Recipe.Ready (T.recipe C r))
      {z : ∀ [Tick], M.F.board.Flag B} (hz : Steam (T.recipe C r) z)
      {ε : HR} (cal : Texture.Calibrated T r ε) :
    ProfileBound W C (copies (Nat.card I) t) z (12 * (Nat.card I : HR)^2 * ε)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
