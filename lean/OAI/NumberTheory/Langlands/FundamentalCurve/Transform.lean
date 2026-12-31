module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MoverAPI
public import OAI.NumberTheory.Langlands.WireSys.Sub.IsInclusion.Inclusion
public import OAI.NumberTheory.Langlands.TensorScalar

/-!
# The slot transform (construction)

Paper 2, fc:ht:bundle and construction of fc:ht:slot. See also SlotJetAPI
(stage generality of the construction) and LiftArrows (criterion to lift
other arrows).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] (l : t.Label G) (s : Sample P G)

/-- The exterior-slot intercept as computed at width v. Constant for v > mass. -/
def slotIntercept (f : Profile G) (v : ℝ) : ℝ :=
  - ((t.T v).d (l.kernel v f)).toReal / t.mult - v * f.moment

namespace Transform

variable [R.NeutralTensor] (c : Bool)

/-- Operates at the stage given by the horizontal wire system for the sample.
`c` toggles form completion. -/
abbrev here := s.D.sub.stage c

/-- Slot bundle at width w. -/
abbrev slot (w f) := ((here s c).slots l).slot w f

/-- The slot transform (on coherent objects and generic fibers). -/
abbrev phi (w : ℝ) (f : Profile G) :=
  (here s c).jet (here s c) l s w 0 f

/-- Scalar action coming from the neutral wires. -/
def scalar (a : Mor (tUnit R.N) (tUnit R.N)) (X : (here s c).H.C) : Mor X X :=
  tScalar (C := (here s c).H.C) ((here s c).F.mapUnit a) X

/-- Construction claims of the slot transform. -/
structure Facts : Prop where
  horizontal : (here s c).Horizontal s c
  ambient : l.HasSlots
  mover : (here s c).MoverLaws (here s c) l s
  all : (here s c).AllSlots l
  rank_slot {w f} : l.SlotOK w f →
    (slot l s c w f).rank = t.mult * f.mass
  ker_finite {v f} : l.SlotOK v f → f.mass < v →
    ↑(((t.T v).d (l.kernel v f)).toReal) = (t.T v).d (l.kernel v f)
  deg_slot {w f v} : l.SlotOK w f → f.mass < v →
    (slot l s c w f).deg = t.mult * (w * f.moment + slotIntercept l f v)
  -- Rank / degree on all coherent objects. The exactness, generic
  -- compatibility and bundle preservation are fields of AddMap itself.
  rank {w f} : l.SlotOK w f → ∀ X,
    (here s c).H.rk ((phi l s c w f).c X) =
      t.mult * f.mass * (here s c).H.rk X
  degree {w f} : l.SlotOK w f → ∀ X,
    (here s c).H.deg ((phi l s c w f).c X) =
      (here s c).H.rk X * (slot l s c w f).deg +
        t.mult * f.moment * (here s c).H.deg X
  linear {w f} : l.SlotOK w f → ∀ a X,
    (phi l s c w f).c.map (scalar s c a X) =
      scalar s c a ((phi l s c w f).c X)
  -- Slot and functor translation
  right {w f} : l.SlotOK w f → ∀ z, l.SlotOK w (f.right z)
  move (z f) : (here s c).Moves (here s c) l (s.D.translate c z) f (f.right z)

  translate {w f} : l.SlotOK w f → ∀ z,
    (here s c).JetPost (here s c) (here s c) l s (s.D.translate c z) w 0 f 0 (f.right z)
  -- Compatibility before and after completion
  incl : ∃ i : BasedMap (here s false).F (here s c).F,
    s.D.sub.IsInclusion s.D.sub i
  completion (i : BasedMap (here s false).F (here s c).F) {w f} :
    s.D.sub.IsInclusion s.D.sub i → l.SlotOK w f →
    Nonempty (AI ((phi l s false w f).c.seq i.c) (i.c.seq (phi l s c w f).c))

end Transform

/-- Slot transform API. -/
class TransformAPI : Prop extends SlotMoverAPI, Jet.SetupAPI where
  facts {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      {l : t.Label G} {s : Sample P G}
      (h : SlotSetup l s) (c : Bool) (hc : c = true → R.FormComplete) :
    Transform.Facts l s c

variable [TransformAPI] [Ambient R] [T2Space G] [SecondCountableTopology G]
variable {l} {m : PrimeMotion P G}

/-- Slot transform, construction, on a phase. -/
theorem phase_transform (ph : l.Phase m) (full : t.Full)
    (c : Bool) (hc : c = true → R.FormComplete) :
    Transform.Facts l m.sample c ∧
    ∀ w (f : Profile G), l.Regular f →
      (f.mass < w ∨ ∃ B : Box L, f ≤ B.profile) → l.SlotOK w f :=
  ⟨TransformAPI.facts (ph.slotSetup full) c hc, fun _ _ reg fits =>
    ⟨ph.firm reg,fits⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
