module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Parade
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.RunSetup.Setup
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.SlotCost
public import OAI.NumberTheory.Langlands.ED.AnomalyDefs

/-!
# Tape and slot formulas
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections ED
open scoped InnerProductSpace

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]

/-- Profile interoperability between two unit phases. -/
structure Pennant.Facts (X : Pennant P L G) (l : t.Label G) : Prop where
  slotOK : X.label.SlotOK = l.SlotOK
  cost {f} : l.RegularLSC f → X.label.slotCost f = l.slotCost f

namespace Parade

variable [Division] {d : Type} [Fintype d]

structure Facts (F : Parade P L G d) (l : t.Label G) (s : Scalar R) : Prop where
  tape_rank {w W} : W ∈ F.domain w → brank (F.T w W) = w + F.shift W
  vertical {w} : 0 < w → s.Vertical (F.domain w) (F.T w)
  tape_gram (M : Matrix d d ℂ →ₗ[ℂ] ℂ)
      (hM : ∀ W : Width d, M W.complex.val = F.shift W)
      {w} (hw : 0 < w) (x y) :
    vgram (F.domain w) (F.T w) x y = M (dir x y)
  rank (w) {f} (hf : l.SlotOK 0 f) (W) :
    brank (F.slot w f W) = f.mass
  degree (w) {f} (hf : l.SlotOK 0 f) (W) :
    bdeg (F.slot w f W) = l.slotCost f + (w + F.shift W - f.mass) * f.moment
  horizontal (w) {f} : l.SlotOK 0 f → 0 < f.mass → s.Horizontal (F.slot w f)
  slot_gram (M : Matrix d d ℂ →ₗ[ℂ] ℂ)
      (hM : ∀ W : Width d, M W.complex.val = F.shift W)
      (w) {f} (hf : l.SlotOK 0 f) (hp : 0 < f.mass) (x y) :
    gram (F.slot w f) x y = M (dir x y) * f.moment / f.mass

namespace Facts

variable {F : Parade P L G d} {l : t.Label G} {s : Scalar R}
variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
  {v : (d → ℂ) →ₗ[ℂ] E}

theorem tape_gram_score (h : F.Facts l s) (hv : F.shift = score v)
    {w} (hw : 0 < w) (x y) :
    vgram (F.domain w) (F.T w) x y = ⟪v y, v x⟫_ℂ := by
  rw [h.tape_gram (scoreC v) (hv.symm ▸ scoreC_width v) hw, scoreC_dir]

theorem slot_gram_score (h : F.Facts l s) (hv : F.shift = score v)
    (w) {f} (hf : l.SlotOK 0 f) (hp : 0 < f.mass) (x y) :
    gram (F.slot w f) x y = ⟪v y, v x⟫_ℂ * f.moment / f.mass := by
  rw [h.slot_gram (scoreC v) (hv.symm ▸ scoreC_width v) w hf hp, scoreC_dir]

end Facts
end Parade

class PennantAPI : Prop where
  facts {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [IsCompactLie G] {l : t.Label G} {m : PrimeMotion P G}
      (h : l.RunSetup m) {X : Pennant P L G} (hx : X.Valid l m) :
    X.Facts l

class ParadeAPI [Division] : Prop where
  facts {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [IsCompactLie G] {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
      (h : l.RunSetup m) (hs : s.Valid)
      {d : Type} [Fintype d] {F : Parade P L G d} (hf : F.Valid l m s) :
    F.Facts l s

end OAI.NumberTheory.Langlands.FundamentalCurve
