module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Palette
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Engine.Wind
public import OAI.NumberTheory.Langlands.ERealDefs

/-!
# Winding pressure bounds on ASC recipes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open GaloisReciprocity _root_.MeasureTheory

variable {S : Static} {G I : Type}

/-- Price to wind a family of flags at depths `d : ℝ → ℝ` (absolute ages). -/
abbrev Rate (S : Static) (G : Type) (A : Alphabet) :=
  Plate → (G → S.Flag A) → (ℝ → ℝ) → EReal

def rise (b : Plate) (κ z t : ℝ) : ℝ :=
  b.a * min 1 (max 0 ((t - z) / κ))

/-- Winding cost integrated over thresholds. -/
def exposure {A : Alphabet} (h : Rate S G A) (b : Plate) (D : G → S.Flag A) (R κ : ℝ) : EReal :=
  eIntegral (volume.restrict (Set.Ioc (-R) R)) (fun z => h b D (rise b κ z))

/-- Rates pay winding bounds. -/
structure Blows (P : Palette S G I) (low : Rate S G P.core) (high : Rate S G P.full)
    (C B τ : ℝ) : Prop where
  packet (b : Plate) (ok : b.OK) (R κ : ℝ) (hr : 1 ≤ R) (pos : 0 < κ) (le : κ ≤ 1) :
    exposure low b P.x R κ ≤ ↑(b.cap C B τ R κ)
  keep (b : Plate) (ok : b.OK) (R : ℝ) (hr : 1 ≤ R) :
    exposure low b P.k R 1 ≤ ↑(b.cap C B τ R 1)
  sensor (b : Plate) (ok : b.OK) (i : I) (bound : C * b.U ≤ τ)
      (d : ℝ → ℝ) (mono : Monotone d) (range : ∀ x, d x ∈ Set.Icc 0 b.a)
      (lip : LipschitzWith 1 d) :
    high b (P.y i) d ≤ ↑(C * (b.U * b.a^2 + τ / Nat.card I) : ℝ)

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
