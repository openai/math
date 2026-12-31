module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee
public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.LiftArrows
public import OAI.NumberTheory.Langlands.ResolutionRegular

/-!
# Slot score

Authoritative wrapper and verification lemmas for P2 fc:ht:bundle.
Also leads into the transform theorem.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Transform

open ArithmeticIntersections Arith Extension
open scoped Ac

variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] (l : t.Label G) (s : Sample P G)
  (c : Bool)

section
local notation "S" => here s c
local notation "ok" => l.SlotOK
local notation "V" => (HStage.slots (here s c) l)
local notation "eval" => HStage.eval (here s c) l

/-- The score includes properties beyond the construction Facts,
including verification of system and slot presentations. -/
structure Score : Prop extends Facts l s c where
  setup : SlotSetup l s

  -- Horizontal system
  gradeMem {X : R.N} (p : R.wires.pred X) : s.D.sub.mem p ↔ s.Core (R.ofN X) p
  act {X : R.N} (p : R.wires.pred X) (z : TimeGroup G) :
    s.D.eval z p = s.act (R.ofN X) z p
  regular : s.D.sub.Regular
  scale : s.D.ScalesDegree
  good : (s.D.sub.horiz c).Good c

  -- Slots
  neutral {w : ℝ} : 0 ≤ w → (t.T w).Neutral
  given : l.SlotValid l.slots l.eval l.boxMap
  box_kernel (B : Box L) {w f} : ok w f → f ≤ B.profile →
    (t.S B w).fiber (l.boxMap B w f).ker = l.slotK B w f

  on_stage : (S).SlotValid l V (eval) ((S).realizeSlot l)
  on_scope {w f} : ok w f → (V).OK w f

  eval_kernel {w f} : ok w f → 0 ≤ w → ∀ n : (t.T w).Neutral,
    ∃ q : ((S).F.bundle n.inN).Cut,
      (S).realize.cut q = l.kernel w f ∧
      ((S).F.bundle n.inN).fiber (eval w f n).ker = q
  eval_epic {w f} : ok w f → f.mass < w → ∀ n, (eval w f n).Epic
  eval_rad {w v f p} : ok w f → p ∈ t.uses → 0 ≤ w → w ≤ v →
    ∀ (n : (t.T w).Neutral) (n' : (t.T v).Neutral), eval w f n ≫ₐ (V).rad p w v f =
      (S).H.obj.map ((S).F.map (show Mor n.inN n'.inN from t.radT p w v)) ≫ₐ eval v f n'
  eval_res {w a b} : (V).GOK w a b → 0 ≤ w → ∀ n,
    eval w b n ≫ₐ (V).res w b a = eval w a n

  -- Moves
  moved {m f g} : (S).Moves S l m f g →
    (S).Move S l m f g (fun w => (S).moveSlot S l m w f g)
  agrees {m f g i} : (S).Move S l m f g i →
    ∀ {w}, ok w f → ok w g → (S).moveSlot S l m w f g = i w
  moved_res {m a a' b b' w} :
    (S).Moves S l m a a' → (S).Moves S l m b b' →
    (V).GOK w a b → (V).GOK w a' b' →
    m.c.Covers ((S).moveSlot S l m w b b') ((S).moveSlot S l m w a a')
      ((V).res w b a) ((V).res w b' a')
  moved_grade {m a a' b b' w} :
    (S).Moves S l m a a' → (S).Moves S l m b b' →
    (V).GOK w a b → (V).GOK w a' b' →
    m.c.Covers ((S).moveGrade S l m w a b a' b') ((S).moveSlot S l m w b b')
      ((V).inc w a b) ((V).inc w a' b')

  -- Phi on constants
  constants {w f} : ok w f →
    Nonempty (AI ((S).F.toAF.seq (phi l s c w f).bundleAF)
      ((S).F.toAF.seq (tRight (slot l s c w f : (S).H.B))))

end

class SlotTheorem : Prop extends Apogee.API where
  score {R : Arith} [Ambient R] {P : PrimePlaces R} {L} {t : Tape P L}
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      {l : t.Label G} {s : Sample P G} :
    SlotSetup l s → ∀ c, (c = true → R.FormComplete) → Score l s c

end OAI.NumberTheory.Langlands.FundamentalCurve.Transform
