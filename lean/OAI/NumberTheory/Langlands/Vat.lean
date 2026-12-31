module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Camp.Letterpress
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.SatArrow
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsoCut

/-!
# Dipping the pages into a jet vat

The page's inclusion and base change give a saturated arrow on jets.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R S : Arith}

theorem AddMap.sat_arrow (m : AddMap R S) {X Y : R.C} {f : Mor X Y}
    (hf : f.SatMono) : (m.c.map f).SatMono := by
  have := hf.bundle
  exact (m.exactC ⟨hf.monic, f.exact_range, f.range.proj_epic⟩).satMono

variable (m : AddMap R S) {A : R.Bundle} {B : S.Bundle}

theorem AddMap.fiber_viaImage (i : IsoA (m.c A.obj) B.obj) (V : Sb A.obj) :
    B.fiber (m.c.subVia i V) =
      ((m.bundle A).map B i.hom).push (m.g.sub (A.fiber V)) := by
  rw [AF.subVia, Bundle.fiber_push (m.bundle A), m.fiber_sub]

theorem TMap.Plate.subVia_range {t : TMap R S} (p : t.Plate A B) {X} {f : Mor X A.obj}
    (hf : f.SatMono) :
    t.c.subVia p.i f.range = B.sat (p.cut (A.fiber f.range)) := by
  have h : B.IsSat (p.cut (A.fiber f.range)) (t.c.subVia p.i f.range) := by
    refine ⟨t.fiber_viaImage p.i _, ?_⟩
    rw [AF.subVia, t.exactC.sub_range, ← Mor.range_seq]
    exact ((t.sat_arrow hf).seq p.i.hom_isIso.satMono).bundle
  exact h.sat_eq.symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Camp

open ArithmeticIntersections Arith WireClass
open scoped Ac

variable {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    {W : WireClass R} {U : R.wires.Sub} {l : t.Label G} {s : Sample P G}
    (h : Camp W U l s)

structure Vat (W : WireClass R) (U : R.wires.Sub) (l : t.Label G) (s : Sample P G)
    (w : ℝ) (b : Profile G) : Prop where
  camp : Camp W U l s
  ok : ((W.deck U).slots l).GOK w 0 b
  broad : b.mass < w

namespace Vat

variable {w : ℝ} {b : Profile G} (v : Vat W U l s w b)
local notation "S" => W.deck U
local notation "Q" => W.quill U

include v in
theorem nn : 0 ≤ w := (Profile.mass_nonneg b).trans v.broad.le

abbrev jet (_v : Vat W U l s w b) := (S).jet (S) l s w 0 b
abbrev cell (_v : Vat W U l s w b) := ((S).slots l).grade w 0 b

include v in
theorem ready : (S).HasJet (S) l s w 0 b := v.camp.lamp.hasJet v.ok

abbrev base (X) : IsoA (v.jet.c ((Q).F X)) ((Q).F X ⊗ₒ v.cell.obj) :=
  v.ready.based.ciso X

abbrev wet (a : W.book U) := (W.desk U a).tensor v.cell

def dip (a : W.book U) : Mor (v.jet.c ((Q).U a)) (v.wet a).obj :=
  v.jet.c.map ((Q).i a) ≫ₐ (v.base ((Q).P a)).hom

theorem dip_sat (a : W.book U) : (v.dip a).SatMono :=
  (v.jet.sat_arrow ((Q).ok a)).seq (v.base _).hom_isIso.satMono

theorem dip_nat {a c : W.book U} (f : Mor a c) :
    v.jet.c.map ((Q).U.map f) ≫ₐ v.dip c =
      v.dip a ≫ₐ (Q).F.map ((Q).P.map f) ▷ₐ v.cell.obj := by
  unfold dip
  rw [← Mor.seq_assoc, ← AF.map_seq, Quill.natural, AF.map_seq,
    Mor.seq_assoc, Mor.seq_assoc]
  congr 1
  exact congrArg ((S).H.obj.map) (v.ready.based.iso.natural ((Q).P.map f))

theorem dip_fiber (a : W.book U) :
    (v.wet a).fiber (v.dip a).range =
      (S).jetCut (S) l s w 0 b (W.pageCut U a) := by
  have eq : (v.dip a).range =
      v.jet.c.subVia (v.base ((Q).P a)) ((Q).i a).range := by
    rw [AF.subVia, v.jet.exactC.sub_range, ← Mor.range_seq]; rfl
  rw [eq]
  exact v.jet.fiber_viaImage (A := W.desk U a) (B := v.wet a) _ _

end Vat
end OAI.NumberTheory.Langlands.FundamentalCurve.Camp
