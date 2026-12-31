module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.DegreeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.JetDegreeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.TiltAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Docket.DegreeAll
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor

/-!
# Degree API from upstream laws
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable {l : t.Label G} {m : Sample P G}
variable {port : Port L}

namespace Docket

variable [Ambient R] (h : Docket l m)
include h
variable {C : R.Bundle} {Y : C.Cut} {f a b : Profile G} {port' : Port L}
variable {u v w k : ℝ} {p q : Nat.Primes}

local notation "S" => port.S t
local notation "T" w:arg => C.tensor (port.S t w)
local notation "F" => port.F l
local notation "D" w:arg f:arg => port.D l w f C
local notation "J" w:arg f:arg => jet l m port w f C Y
local notation "Γ" w:arg => KernelSource.sections (jetSource l) m w C Y

variable [T2Space G] [SecondCountableTopology G]
variable [Bundle.HaveQLoss R] [TotalKit R] [JetDegreeAPI] [TiltAPI]


local notation "B'" => C.tensor (port'.S t w)
local notation "D'" => port'.D l w f C
local notation "J'" => jet l m port' w f C Y
local notation "ρ" => C.obj ◁ₐ port.res port' t w

theorem res (fw : port.Thick l w f) (hy : m.Code C Y) (le : port' ≤ port)
    (fw' : port'.Thick l w f) :
    (ρ).push ((T w).sat (J w f)) ⊔ (B').sat D' = (B').sat J' := by
  have q := h.slots.resIso fw.fits fw.regular le fw'.fits
  have ep : (ρ).range ⊔ (B').sat D' = ⊤ := by
    apply (q.tensor C).zero_iff.mp
    have d := q.zero_iff.mpr (h.slots.res_range fw.toFirm fw.broad le fw'.broad)
    rw [q.loss_tensor isBoundedSize_deg.toIsTorsionSize, d, mul_zero]
  have r := (h.paid fw' hy).rational
  have hj : ((T w).map (B') (ρ)).pull J' = J w f := by
    rw [Bundle.map_tensor, Bundle.map_aid]
    exact (h.gen.lift fw.fits).res hy.core le fw'.fits
  have hd := ((h.den fw'.solid C).sat_le_sat r).mpr ((h.gen.lift fw'.fits).den_le hy.core)
  rw [← hj, r.sat_pull, Mor.push_pull]
  conv_rhs => rw [← inf_top_eq ((B').sat J'), ← ep]
  rw [inf_comm]
  exact (grCut_alt hd (ρ).range).trans (by rw [inf_comm])

theorem thick_laws (fw : port.Thick l w f) (hy : m.Code C Y) :
    ThickLaws l m port w f C Y where
  rational := (h.paid fw hy).rational
  degree := (h.paid fw hy).eq
  eval lo hw hm := (h.high fw hy lo hw hm).2
  rational_sub le r := (h.layers_paid fw.solid hy (h.paid fw hy) le_rfl le r r).1
  rational_layer l k a b := (h.layers_paid fw.solid hy (h.paid fw hy) l k a b).2.1
  degree_layer l k a b := (h.layers_paid fw.solid hy (h.paid fw hy) l k a b).2.2.1
  restrict l k a b := (h.layers_paid fw.solid hy (h.paid fw hy) l k a b).2.2.2
  res := h.res fw hy

theorem res_sub {g : Profile G} (gw : port.Thick l w g) (hy : m.Code C Y) (fg : f ≤ g)
    (le : port' ≤ port) (fw' : port'.Thick l w f) :
    (ρ).push ((T w).sat (J w g)) ⊔ (B').sat D' = (B').sat J' := by
  have fw : port.Thick l w f := ⟨fw'.toFirm, gw.broad.mono fg, fw'.lsc⟩
  have hd : (ρ).push ((T w).sat (D w f)) ≤ (B').sat D' :=
    Mor.push_le_iff.mpr ((h.slots.resIso fw.fits fw.regular le fw'.fits).tensor C).pull_sat.ge
  rw [← h.res fw hy le fw',
    ← (h.thick_laws gw hy).restrict fg le_rfl
      (h.slots.rational gw.fits.valid fw.regular) (h.slots.rational gw.fits.valid gw.regular),
    Mor.push_sup, sup_assoc, sup_eq_right.mpr hd]

theorem degree : DegreeLaws l m where
  toGenericLaws := h.gen
  slots := h.slots
  thick := h.thick_laws
  slot_res {A B} w {C Y} le hy := by
    have e := h.res_sub (h.thick A w) hy (Box.profile_mono le)
      (show Port.slot B ≤ Port.slot A from le) (h.thick B w)
    rw [h.gen.slot_den, Bundle.sat_bot, sup_bot_eq] at e
    exact e

end Docket

theorem Setup.docket [Ambient R] [T2Space G] [SecondCountableTopology G] [KernelAPI]
    [GenericAPI] [SlotAPI] (h : Setup l m) (hf : t.Full) (loss : ∀ port, RadLoss l port) :
    Docket l m where
  toSetup := h
  gen := h.genericLaws
  slots := h.slotLaws hf
  act := h.good.sample.action
  sec := h.good.sectionLaws
  loss := loss

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
