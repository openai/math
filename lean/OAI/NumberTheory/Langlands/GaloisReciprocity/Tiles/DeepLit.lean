module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal.API
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Range

/-!
# On deep sheets

Access requested on very deep worlds with spare characters for
passive synthesis. Shared for direct tests and the far witness.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands ArithmeticGeometry.Langlands
open Literal Logic.Langlands.Pulse Real


section
variable [Scope] [Clock] {M : Mission}

/-- Deep world range margin. -/
structure Abyss (L : ∀ [Tick], Stage M) (H prec : ∀ [Tick], ℝ) : Prop where
  height : Huge (glim H)
  rich : PowerGap rate (glim H).exp
  deep : ∃ K : ℕ, Often (L.DeepKit K H)
  lower : glim H ≺ₙ glim prec
  upper : glim prec ≺ₙ (glim H).exp
end

/-- Synthesis for literal tiles and probes. -/
class DeepLit : Prop where
  light [Scope] [Clock] {M : Mission} {k : ℝ} {L : ∀ [Tick], Stage M}
    {H P prec : ∀ [Tick], ℝ} {B : ∀ [Tick], Pack.Box ℝ}
    {S : ∀ [Tick], Sheet M} {V : ∀ [Tick], Alphabet}
    {u : ∀ [Tick], V → ℝ}
    (law : Law M M.d k)
    (w : Abyss L H prec)
    (paper : Paper k L P B prec S)
    (size : Often (log (Nat.card V) ≤ prec ∧ ∀ v, |u v| ≤ 1)) :
    ∃ spool : ∀ [Tick], Alphabet,
      ∀ {A : ∀ [Tick], Alphabet} {a : ∀ [Tick], Setup S V A},
        Tune prec a → (∀ [Tick], a.Room spool) →
        Negligible base (glim (a.amp^2 * (H + B.err))) →
        ∀ {b : ∀ [Tick], Band}, Docked H b →
          OpenBand a L M.d b ∧ Stroke.Lit L.C (a.probe L M.d b u)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
