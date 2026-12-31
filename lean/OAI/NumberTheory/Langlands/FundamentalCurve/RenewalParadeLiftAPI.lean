module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Parade.ParadeStage
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalPennantLiftAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.MotionHeight

/-!
# Horizontal pencils
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections ED

section

variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.NeutralTensor]
variable {d : Type} [Fintype d]
variable (F : Parade P L G d)
variable (m : PrimeMotion P G) (close : Bool)

local notation "S" => m.D.sub.stage close

namespace Parade

/-- Lifted slot at a Lie level: elliptic family and its comparisons. -/
structure SlotLift (s : Scalar R) (w : ℝ) (f : Profile G) : Prop where
  pencil : IsPencil (m.scalar s close).target Set.univ (F.slotH S w f)
  cmp_natural :
    ((F.slotH S w f).post (S).realize.bundleAF).Natural
      (F.slot w f) Set.univ (F.slotCmp S w f)
  cmp_iso (W) : (F.slotCmp S w f W).IsIso
  translate_natural (z) :
    ((F.slotH S w f).post (m.D.translate close z).bundleAF).Natural
      (F.slotH S w (f.right z)) Set.univ
      (F.slotMove S S (m.D.translate close z) w f (f.right z))
  translate_iso (z W) :
    (F.slotMove S S (m.D.translate close z) w f (f.right z) W).IsIso

/-- Horizontal slot and tape facts at a Lie level. -/
structure LiftKit (l : t.Label G) (s : Scalar R) : Prop where
  pennant (W) : (F W).LiftKit l m close
  slot (w) {f} : l.SlotOK 0 f → F.SlotLift m close s w f
  eval (w) {f} : l.SlotOK 0 f →
    (F.TH S w).Natural (F.slotH S w f) (F.domain w) (F.evalH S w f)
  covers_eval (w) {f} (hf : l.SlotOK 0 f) {W} (hW : W ∈ F.domain w) :
    (S).realize.bundleAF.Covers (F.TCmp S w W) (F.slotCmp S w f W)
      (F.evalH S w f W) (F.eval w f W)
  res (w) {f g} : l.SlotOK 0 f → l.SlotOK 0 g → g ≤ f →
    (F.slotH S w f).Natural (F.slotH S w g) Set.univ (F.resH S w f g)
  rad {p u w f} : p ∈ t.uses → u ≤ w → l.SlotOK 0 f →
    (F.slotH S u f).Natural (F.slotH S w f) Set.univ (F.radH S p u w f)
  tape {w} : (F.domain w).Nonempty → IsPencil (m.scalar s close).target
    (F.domain w) (F.TH S w)
  tape_natural (w) :
    ((F.TH S w).post (S).realize.bundleAF).Natural
      (F.T w) (F.domain w) (F.TCmp S w)
  tape_iso {w W} : W ∈ F.domain w → (F.TCmp S w W).IsIso

end Parade
end

class ParadeLiftAPI [Division] : Prop where
  liftKit
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
        [IsCompactLie G]
      {L : ℝ}
      {R : Arith} {P : PrimePlaces R} {t : Tape P L}
      [R.NeutralTensor]
      {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
      {d : Type} [Fintype d]
      (h : l.RunSetup m) (hs : s.Valid)
      {F : Parade P L G d} (hf : F.Valid l m s) (close : Bool) :
    F.LiftKit m close l s

end OAI.NumberTheory.Langlands.FundamentalCurve
