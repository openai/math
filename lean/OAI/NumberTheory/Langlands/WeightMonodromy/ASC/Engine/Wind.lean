module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Cap
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Engine
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Plate.Display

/-!
# Winding cost law
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC

open GaloisReciprocity

variable {K : Sky} {S : Static} {I : Type}

namespace Engine

variable [Fintype I] {F : Surface K S} {P : Palette S K.G I} (E : Engine F P)

structure Wind (C B τ : ℝ) : Prop where
  packet (b : Plate) (ok : b.OK) (R κ : ℝ) (hr : 1 ≤ R) (pos : 0 < κ) (le : κ ≤ 1) :
    E.cost (-R) R ((F.slot _).run P.corePort (b.wind F .high κ P.x)) ≤
      ↑(b.cap C B τ R κ)
  keep (b : Plate) (ok : b.OK) (R : ℝ) (hr : 1 ≤ R) :
    E.cost (-R) R ((F.slot _).run P.corePort (b.wind F .high 1 P.k)) ≤
      ↑(b.cap C B τ R 1)
  /-- Sensor. Depth as a fraction of age = `f`. -/
  sensor (b : Plate) (ok : b.OK) (i : I) (bound : C * b.U ≤ τ)
      (f : ℝ → ℝ) (mono : Monotone f) (range : ∀ x, f x ∈ Set.Icc 0 1)
      (lip : LipschitzWith 1 (fun x => b.a * f x))
      (d : K.G → S.Flag P.full) (map : ∀ g, (d g).toScore = (P.y i g).map f mono) :
    E.fee (b.layer F .low d) ≤
      ↑(C * (b.U * b.a^2 + τ / Fintype.card I) : ℝ)

end Engine

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC
