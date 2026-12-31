module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Basic
public import OAI.NumberTheory.Langlands.PortAPI
public import OAI.NumberTheory.Langlands.RankedGrade
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Generic jet laws

Unnormalized, lifted cuts. Coefficient first, core hypotheses incorporate neutrality.
All statements at fitting widths including endpoint; estimates are exact before passage
to specialization. `LiftLaws` concerns one packet, `LayerLaws` one grade (including all PP
calculus on coefficients), `GenericLaws` concerns a phase system (no fullness needed).
Thin increments use actual representatives; the jet values themselves are insensitive
to a.e. changes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- A lower slope bound on a cut. -/
def SlopeLower (C : R.Bundle) (Y : C.Cut) (k : ℝ) : Prop :=
  ∀ Z ≤ Y, C.d Z + ((k * (rk Y - rk Z) : ℝ) : EReal) ≤ C.d Y

variable (l : t.Label G) (m : Sample P G) (port : Port L) (w : ℝ)

local notation "J" => jet l m port w
local notation "D" => port.D l w
local notation "S" => port.S t w
local notation "Core" => m.Core
local notation "Code" => m.Code

structure LiftLaws (f : Profile G) : Prop where
  fits : port.Fits w f
  isJet {C Y} : Core C Y → IsJet l m port w f C Y (J f C Y)
  unique {C Y X} : Core C Y → IsJet l m port w f C Y X → J f C Y = X
  den_le {C Y} : Core C Y → D f C ≤ J f C Y
  gap_le {C Y Z} : Core C Y → Core C Z →
    gap (J f C Y) (J f C Z) ≤ t.mult * f.mass * gap Y Z
  visible {C Y} : Core C Y → (C.tensor S).Visible (J f C Y)
  image_le {C Y} : Core C Y → 0 ≤ w → baseImage l m port w f C Y ≤ J f C Y
  image_eq {C Y k} : Code C Y → SlopeLower C Y k → 0 ≤ w → f.mass ≤ w + k →
    baseImage l m port w f C Y = J f C Y
  rad {C Y p w'} : Core C Y → p ∈ t.uses → w ≤ w' →
    (C.gen ◁ₐ port.radG t p w w').pull (jet l m port w' f C Y) = J f C Y
  res {C Y} {port' : Port L} : Core C Y → port' ≤ port → port'.Fits w f →
    (C.gen ◁ₐ port.resG port' t w).pull (jet l m port' w f C Y) = J f C Y
  restrict {C Y a} : Core C Y → a ≤ f → J f C Y ⊔ D a C = J a C Y
  congr {C Y g} : Core C Y → port.Fits w g → dist f g = 0 → J f C Y = J g C Y

theorem LiftLaws.rank {l m port w} {f : Profile G} (h : LiftLaws (t := t) l m port w f)
    {C Y} (hc : m.Core C Y) :
    rk (jet l m port w f C Y) = rk (port.D l w f C) + t.mult * f.mass * rk Y :=
  (h.isJet hc).rank

section
variable (a b : Profile G)
local notation "H" => layer l m port w a b
local notation "r" => t.mult * Profile.mass (b - a)

structure LayerLaws : Prop where
  le : a ≤ b
  fits : port.Fits w b
  den_le {C Y} : Core C Y → D b C ≤ H C Y
  visible {C Y} : Core C Y → (C.tensor S).Visible (H C Y)
  grade {C Y f} : Core C Y → b ≤ f → port.Fits w f →
    grCut (D b C) (D a C) (J f C Y) = H C Y
  rank {C Y} : Core C Y → rk (H C Y) = rk (D b C) + r * rk Y
  gap_layer {C Y Z} : Core C Y → Core C Z → gap (H C Y) (H C Z) = r * gap Y Z
  dist_layer {C Y Z} : Core C Y → Core C Z → dist (H C Y) (H C Z) = r * dist Y Z
  mono {C Y Z} : Core C Y → Core C Z → Y ≤ Z → H C Y ≤ H C Z
  inf {C Y Z} : Core C Y → Core C Z → H C (Y ⊓ Z) = H C Y ⊓ H C Z
  sup {C Y Z} : Core C Y → Core C Z → H C (Y ⊔ Z) = H C Y ⊔ H C Z
  push {A C : R.Bundle} {u : Mor A.gen C.gen} {Y} :
    Core A Y → C.Neutral → A.Integral C u →
    H C (u.push Y) = (u ▷ₐ (S).gen).push (H A Y) ⊔ D b C
  pull {A C : R.Bundle} {u : Mor A.gen C.gen} {Y} :
    Core C Y → A.Neutral → A.Integral C u →
    H A (u.pull Y) = (u ▷ₐ (S).gen).pull (H C Y) ⊓ D a A
  gap_push {A C : R.Bundle} {u : Mor A.gen C.gen} {Y Z} :
    Core A Y → Core C Z → A.Integral C u →
    gap ((u ▷ₐ (S).gen).push (H A Y)) (H C Z) = r * gap (u.push Y) Z
  clear {C : R.Bundle} {Y} : C.Neutral → C.Clear Y →
    H C Y = grCut (D b C) (D a C) ((tRight (S).gen).sub Y)
  cyl {A C : R.Bundle} {Y} :
    Core C Y → A.Neutral →
    H (A.tensor C) ((tLeft A.gen).sub Y) =
      (tAssoc A.gen C.gen (S).gen).hom.pull ((tLeft A.gen).sub (H C Y))

end

structure GenericLaws : Prop where
  packet : PacketLaws l
  dense {C Y} : Core C Y → ∃ Z : ℕ → C.Cut, Tendsto Z atTop (𝓝 Y) ∧
    ∀ n, Code C (Z n) ∧ C.d Y ≤ C.d (Z n) ∧ ∃ k, SlopeLower C (Z n) k
  lift {P₀ : Port L} {w f} : P₀.Fits w f → LiftLaws l m P₀ w f
  layers {P₀ : Port L} {w a b} : a ≤ b → P₀.Fits w b → LayerLaws l m P₀ w a b
  thin {C Y} : Core C Y → ∀ ε : ℝ, 0 < ε →
    ∃ U ∈ 𝓝 (1 : TimeGroup G), ∃ c : ℝ, 0 < c ∧
      ∀ {P₀ : Port L} {w} {a b : Profile G} {z}, a ≤ b → P₀.Fits w b →
      (b - a).Thin U c z →
      dist (layer l m P₀ w a b C Y)
        (grCut (P₀.D l w b C) (P₀.D l w a C)
          ((tRight (P₀.S t w).gen).sub (m.act C z Y))) ≤
        t.mult * (b - a).mass * ε
  tape {C Y} {w} {f : Profile G} : Core C Y → f.mass ≤ w →
    Core (C.tensor (t.T w)) (jet l m .tape w f C Y)
  act {C Y} {w} {f : Profile G} : Core C Y → f.mass ≤ w → ∀ z,
    m.act (C.tensor (t.T w)) z (jet l m .tape w f C Y) =
      jet l m .tape w (f.right z) C Y

class GenericAPI : Prop where
  genericLaws : ∀ {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] {l : t.Label G} {m : Sample P G},
    Setup l m → GenericLaws l m

namespace GenericLaws

variable {l m port w} (h : GenericLaws l m) {f : Profile G}
variable {C : R.Bundle} {Y Z : C.Cut}
include h

theorem D_zero (hw : port.Valid w) (C : R.Bundle) : D 0 C = ⊤ := by
  rw [Port.D, h.packet.zero hw, AF.sub_top]

theorem layer_zero (hw : port.Valid w) (f C Y) : layer l m port w 0 f C Y = J f C Y := by
  rw [layer, h.D_zero hw, inf_top_eq]

theorem atZero (hf : port.Fits w f) : LayerLaws l m port w 0 f :=
  h.layers bot_le hf

theorem gap_jet (hf : port.Fits w f) (hy : Core C Y) (hz : Core C Z) :
    gap (J f C Y) (J f C Z) = t.mult * f.mass * gap Y Z := by
  simpa only [h.layer_zero hf.valid, tsub_zero] using (h.atZero hf).gap_layer hy hz

theorem dist_jet (hf : port.Fits w f) (hy : Core C Y) (hz : Core C Z) :
    dist (J f C Y) (J f C Z) = t.mult * f.mass * dist Y Z := by
  simpa only [h.layer_zero hf.valid, tsub_zero] using (h.atZero hf).dist_layer hy hz

theorem mono (hf : port.Fits w f) (hy : Core C Y) (hz : Core C Z) (hle : Y ≤ Z) :
    J f C Y ≤ J f C Z := by
  simpa only [h.layer_zero hf.valid] using (h.atZero hf).mono hy hz hle

theorem inf (hf : port.Fits w f) (hy : Core C Y) (hz : Core C Z) :
    J f C (Y ⊓ Z) = J f C Y ⊓ J f C Z := by
  simpa only [h.layer_zero hf.valid] using (h.atZero hf).inf hy hz

theorem sup (hf : port.Fits w f) (hy : Core C Y) (hz : Core C Z) :
    J f C (Y ⊔ Z) = J f C Y ⊔ J f C Z := by
  simpa only [h.layer_zero hf.valid] using (h.atZero hf).sup hy hz

theorem clear (hf : port.Fits w f) (hc : C.Neutral) (hy : C.Clear Y) :
    J f C Y = (tRight (S).gen).sub Y ⊔ D f C := by
  simpa only [h.layer_zero hf.valid, grCut, h.D_zero hf.valid, inf_top_eq] using
    (h.atZero hf).clear hc hy

variable {A : R.Bundle}

theorem cyl (hf : port.Fits w f) (hy : Core C Y) (ha : A.Neutral) :
    J f (A.tensor C) ((tLeft A.gen).sub Y) =
      (tAssoc A.gen C.gen (S).gen).hom.pull ((tLeft A.gen).sub (J f C Y)) := by
  simpa only [h.layer_zero hf.valid] using (h.atZero hf).cyl hy ha

variable {u : Mor A.gen C.gen} {X : A.Cut}

theorem pull (hf : port.Fits w f) (hy : Core C Y) (ha : A.Neutral) (hu : A.Integral C u) :
    J f A (u.pull Y) = (u ▷ₐ (S).gen).pull (J f C Y) := by
  simpa only [h.layer_zero hf.valid, h.D_zero hf.valid, inf_top_eq] using
    (h.atZero hf).pull hy ha hu

theorem push (hf : port.Fits w f) (hx : Core A X) (hc : C.Neutral) (hu : A.Integral C u) :
    J f C (u.push X) = (u ▷ₐ (S).gen).push (J f A X) ⊔ D f C := by
  simpa only [h.layer_zero hf.valid] using (h.atZero hf).push hx hc hu

theorem gap_push (hf : port.Fits w f) (hx : Core A X) (hy : Core C Y) (hu : A.Integral C u) :
    gap ((u ▷ₐ (S).gen).push (J f A X)) (J f C Y) =
      t.mult * f.mass * gap (u.push X) Y := by
  simpa only [h.layer_zero hf.valid, tsub_zero] using (h.atZero hf).gap_push hx hy hu

theorem slot_den (B : Box L) (w C) :
    (Port.slot B).D l w B.profile C = ⊥ := by
  rw [Port.D, Port.F]
  change (tLeft C.gen).sub (l.slotK B w B.profile) = ⊥
  rw [h.packet.slotK_bot, AF.sub_bot]

end GenericLaws
theorem Setup.genericLaws [Ambient R] [T2Space G] [SecondCountableTopology G]
    [GenericAPI] {l : t.Label G} {m : Sample P G} (h : Setup l m) :
    GenericLaws l m := GenericAPI.genericLaws h

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
