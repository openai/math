module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive.Site
public import OAI.ArithmeticGeometry.Langlands.Pack.Arithmetic

/-!
# Sweep-deck specifications
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive

open Analysis.Langlands
open Logic.Langlands.Pulse ArithmeticGeometry.Langlands.Pack Real

def purse (M : Mission) (r : ℝ) := 1 + (M.r*2+2 : ℝ)*r

section
variable [Scope] [Clock] {M : Mission}
  (T : ∀ [Tick], ℝ) (a : ∀ [Tick], Pad ℝ)
  (L : ∀ [Tick], Stage M) (P : ∀ [Tick], ℝ) (n : ∀ [Tick], ℕ)

/-- Site at a limited clock. -/
structure Lodge : Prop extends Site T a L P n where
  limit : PowerGap fuel (glim T).exp
  layers : Moderate base (glim (fun [Tick] => (a.layers:ℝ)))

end

/-- Shallow kit: bounded assay. -/
def ProbeDecks (M : Mission) : Prop :=
  ∀ [Scope] [Clock]
    {T : ∀ [Tick], ℝ} {a : ∀ [Tick], Pad ℝ} [∀ [Tick], NeZero a.radix]
    {L : ∀ [Tick], Stage M} {P : ∀ [Tick], ℝ} {n : ∀ [Tick], ℕ} [∀ [Tick], NeZero n] {r : ℝ},
    Lodge T a L P n → Asphalt L P → 1 ≤ r →
    Often (a.digits = 1 ∧ a.depth ≤ r*a.size) →
      ∃ d : ∀ [Tick], Sweep.Deck L.toMill a, Sweep.Enabled T realBase (M.value M.d) d ∧
      ∀ {N : ℕ} [NeZero N] {b : ∀ [Tick], Fin N → Band}, Sweep.Dim T b d → N ≤ 4*purse M r

/-- Deep kit: specified initial readings on a roomy deck. -/
def DiveDecks (M : Mission) : Prop :=
  ∀ [Scope] [Clock]
    {T : ∀ [Tick], ℝ} {a : ∀ [Tick], Pad ℝ} [∀ [Tick], NeZero a.radix]
    {L : ∀ [Tick], Stage M} {n : ∀ [Tick], ℕ} [∀ [Tick], NeZero n] {K : ℕ},
    Lodge T a L (exp (3*rise a)) n → Chart T a → 0 < K →
    Often (L.DeepKit K (rise a)) →
      ∃ (d : ∀ [Tick], Sweep.Deck L.toMill a) (p : ∀ [Tick], Port (Base a M.r n) d.A),
        Sweep.Enabled T realBase (M.value M.d) d ∧
        ∀ {b : ∀ [Tick], Band}, Docked (2*T) b →
          Often (d.x b 0 = L.veil .low b (temp a) p a.shift)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive
