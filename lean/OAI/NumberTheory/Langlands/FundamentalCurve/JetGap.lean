module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.GenericAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
public import OAI.NumberTheory.Langlands.FundamentalCurve.IsReading.GapChange
public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.Jet

/-! Read a gap through the jet functor. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {l : t.Label G} {s : Sample P G}
  {w : ℝ} {a b : Profile G}

namespace HStage

variable [R.NeutralTensor] {W : WireClass R} {S T : HStage R W}

private lemma realizeGF_iso
    (hi : (T.realizeGrade l w a b).IsIso)
    (X : W.N) : (T.realizeCoeff _ _ (T.realizeGrade l w a b) X).IsIso :=
  .seq (T.realize.tc.mul _ _).inv_isIso ((T.realize.ciso X).tensor hi.iso).hom_isIso

variable {X : W.N} {p q : (S.F.bundle X).Cut}
local notation "X₀" => S.F.bundle X
local notation "X₁" => Bundle.tensor (T.F.bundle X) (Slots.grade (T.slots l) w a b)
local notation "J" => S.jet T l s w a b
local notation "X₂" => Bundle.tensor (W.ofN X) (l.slots.grade w a b)
local notation "B" p:max => l.gradeJet s w a b (W.ofN X) (S.realize.cut p)

theorem HasJet.gap (h : S.HasJet T l s w a b) (hi : (T.realizeGrade l w a b).IsIso)
    {f} (r : IsReading f)
    (hp : (X₀).Rational p) (hq : (X₀).Rational q) :
    (X₂).Rational (B p) ∧ (X₂).Rational (B q) ∧
    readGap (fun Z => f (T.realize.c ((J).c Z))) ((X₀).sat p) ((X₀).sat q) =
      readGap f ((X₂).sat (B p)) ((X₂).sat (B q)) := by
  obtain ⟨hu, hv, e⟩ := (r.precomp T.realize.exactC.rightExact).gap_change J X₁ _ (h.baseIso X) hp hq rfl rfl
  rw [e]
  exact r.gap_change T.realize.toAddMap X₂ _ (realizeGF_iso hi X) hu hv (h.realize_cut p) (h.realize_cut q)

end HStage

namespace Jet

variable {P₀ : Port L} (hg : GenericLaws l s) (hs : l.HasSlots) (hpj : l.PortJets s)
    (ok : l.SlotOK w b) (hb : P₀.Broad w b)
    (hr : (P₀.S t w).Rational (P₀.F l w b)) (hi : (l.slots.inc w 0 b).IsIso)
    {X : R.Bundle}

include hg hs hpj ok hb hr

theorem seed_pull {Y} (hy : s.Core X Y) :
    (X.gen ◁ₐ l.portG P₀ w b).pull (l.seedJet s w b X Y) =
      jet l s P₀ w b X Y := by
  rw [hpj _ ok hb _ hy, Mor.pull_push, sup_of_le_left]
  change ((tLeft X.gen).map ((P₀.S t w).map _ _)).ker ≤ _
  rw [← (R.exact_leftG _).sub_ker, ← Bundle.fiber_ker, hs.portMap_ker _ ok hb, hr.fiber_sat]
  exact (hg.lift hb.fits).den_le hy

local notation "X₂" => X.tensor (l.slots.grade w 0 b)
local notation "X₃" => X.tensor (P₀.S t w)

include hi
theorem cover_grade :
    ∃ f : Mor (X₃).obj (X₂).obj, f.Epic ∧ ∀ ⦃Y⦄, s.Core X Y →
      ((X₃).map X₂ f).pull (l.gradeJet s w 0 b X Y) = jet l s P₀ w b X Y := by
  refine ⟨X.obj ◁ₐ (l.portMap P₀ w b ≫ₐ hi.iso.inv),
    (R.exact_left _).map_epic ((hs.portMap_epic _ ok hb).seq hi.iso.inv_isIso.epic), ?_⟩
  intro Y hy
  unfold Tape.Label.gradeJet
  rw [Bundle.map_tensor, Bundle.map_aid]
  change ((tLeft X.gen).map ((P₀.S t w).map _ _)).pull
    (((tLeft X.gen).map ((l.slots.grade _ _ _).map (l.slots.slot w b) hi.iso.hom)).pull _) = _
  rw [← Mor.seq_pull, ← AF.map_seq, ← Bundle.map_seq, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]
  exact seed_pull hg hs hpj ok hb hr hy

end Jet
end OAI.NumberTheory.Langlands.FundamentalCurve
