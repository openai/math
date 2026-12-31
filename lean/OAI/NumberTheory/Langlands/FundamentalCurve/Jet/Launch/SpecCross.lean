module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Launch.SpecWindow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Restriction
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.WindowIso.WindowIsoTensor
import OAI.NumberTheory.Langlands.Mor.TorsionGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.GenericLaws.GenericMore
import OAI.NumberTheory.Langlands.TapePrimes

/-!
# Slot jets on comparisons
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

namespace Launch

variable [Ambient R] [T2Space G] [SecondCountableTopology G] (h : Launch l m)
variable {A B : Box L} {C : R.Bundle} {Y : C.Cut}
variable {p q : Nat.Primes} {x y w u k : ℝ} (hp : p ∈ t.uses)
include h hp

local notation "sp" => Specialization.spTensor (P.spec p) x y C
local notation "J" B:arg w:arg Y:arg => sp (t.S B w) (slotJet l m B w C Y)
local notation "rad" B:arg => AF.map (tLeft C.obj) (t.radSR p q B u w x y)
local notation "ev" B:arg => AF.map (tLeft C.obj) (t.evR p B w x y)
local notation "Γ" => sp (t.T w) (KernelSource.sections (jetSource l) m w C Y)

theorem slot_rad (hy : m.Core C Y) (hq : q ∈ t.uses) (ne : q ≠ p) (le : u ≤ w)
    (B : Box L) :
    (rad B).IsIso ∧ (rad B).push (J B u Y) = J B w Y := by
  have := h.setup.tape.places.spec hp
  have e := (tLeft C.obj).map_isIso (h.setup.tape.radSR_iso hp hq ne B le x y)
  have r : (rad B).QuotIso (J B u Y) (J B w Y) := (WindowIso.spTensor_iff ..).mp
    ((h.places (P.spec p) (h.setup.thick B u).fits hy).rad le hq
      (h.setup.tape.places.coprime hp hq ne.symm) x y)
  exact ⟨e, by rw [← r.pull, e.epic.push_pull]⟩

theorem slot_eval (hy : m.Code C Y) (lo : SlopeLower C Y k) (hw : 0 ≤ w)
    (hm : (B.profile (G := G)).mass ≤ w + k) :
    (ev B).push Γ = J B w Y := by
  have := h.setup.tape.places.spec hp
  have e := (h.places (P.spec p) (h.setup.thick B w).fits hy.core).eval hy lo hw hm x y
  rw [h.slot_den, Specialization.sp_bot, sup_bot_eq] at e
  exact (WindowIso.push_spTensor ..).trans (congrArg _ e)

variable {f : t.ComparisonType p x y A B}
local notation "tr" z:arg => AF.map (tLeft C.obj) (f z)

theorem slot_compare_bounded (hy : m.Code C Y) (lo : SlopeLower C Y k)
    (hf : t.Comparison p x y A B f) :
    (tr u).push (J A u Y) = J B u Y := by
  obtain ⟨q,hq,ne⟩ := h.setup.tape.exists_other p
  obtain ⟨w,le,hw,a,b⟩ : ∃ w, u ≤ w ∧ 0 ≤ w ∧
      (A.profile (G := G)).mass ≤ w+k ∧ (B.profile (G := G)).mass ≤ w+k := by
    simp only [← sub_le_iff_le_add, ← max_le_iff]
    exact ⟨_,le_rfl⟩
  have r := h.slot_rad (x := x) (y := y) hp hy.core hq ne le
  apply (r B).1.monic.push_injective
  rw [(r B).2, ← Mor.seq_push, ← AF.map_seq, ← hf.rad hq le, AF.map_seq, Mor.seq_push, (r A).2,
    ← h.slot_eval hp hy lo hw a, ← Mor.seq_push, ← AF.map_seq, hf.ev hw]
  exact h.slot_eval hp hy lo hw b

theorem slot_compare (hy : m.Core C Y) (hf : t.Comparison p x y A B f) :
    (tr u).push (J A u Y) = J B u Y := by
  have := h.setup.tape.places.spec hp
  obtain ⟨Z,hz,d⟩ := h.dense hy
  have c (B) : Tendsto (fun n => J B u (Z n)) atTop (𝓝 (J B u Y)) :=
    (Mor.gapT _).push.continuousAt.tendsto.comp
      (((P.spec p).continuous_sp ..).continuousAt.tendsto.comp
        (h.tendsto_cut (h.setup.thick B u).fits hy
          (Eventually.of_forall fun n => (d n).1.core) hz))
  apply tendsto_nhds_unique_of_eventuallyEq
    ((C.obj ◁ₐ f u).gapT.push.continuousAt.tendsto.comp (c A)) (c B)
  apply Eventually.of_forall
  intro n
  obtain ⟨code,_,_,lo⟩ := d n
  exact h.slot_compare_bounded hp code lo hf

omit hp

theorem specialization : SpecializationLaws l m where
  toDegreeLaws := h.toDegreeLaws
  places hf hy _ _ := h.places _ hf hy
  slot_cross {_ _ _ _} _ {_ _ _ _} hp c hy := h.slot_compare hp hy (h.setup.tape.cross_comparison hp c)

end Launch

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
