module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ScreenPoints
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.LatticeTracks
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Representatives
public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Metric

/-!
# Product tracks

Rule for display (pack), calls tensoring on right, and thus membership.
Adapts Conjecture.Template.Close.Stereo, OperatorBounds.WeftP.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Screen
open OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice Circuit OAI.Analysis

variable {ι : Type}

private lemma call_equal_scale [Hot] {C : PriceSystem ι} {d e : Bulk ι} {X : Frame ι}
    (h : d = e) (p : C.Fits d e) (x y : AmbientLattice C d X) :
    call (x.rescale p) (y.rescale p) = call x y := by
  cases h; rw [AmbientLattice.rescale_self,AmbientLattice.rescale_self]

variable [OperatorBounds] {m : ValuedScale ι} {s : Screen m} {X Y : Safe m}
variable {x x' : Track X} {y y' : Track Y}

abbrev roll (s : Screen m) (x : Track X) := (s.play x).briq.scroll

lemma accurate : (s.roll x).Accurate s.C (s.roll y) :=
  Scroll.accurate_gen_left ..

lemma display_prod (s : Screen m) (x : Track X) (y : Track Y) :
    s.display (x.prod y) = ((s.roll x).pack (s.roll y)).lat s.C :=
  (Track.lat_prod s.C (s.play x) (s.play y)).trans (Scroll.pack_briq ..).symm

lemma InFrame.prod (h : s.InFrame x) (k : s.InFrame y) : s.InFrame (x.prod y) := by
  rw [InFrame, display_prod]
  exact accurate.same_pack h k

lemma Sharp.val_prod (h : s.Sharp x) (k : s.Sharp y) :
    (s.cell x ⊠ s.cell y).val = s.display (x.prod y) := by
  rw [display_prod]
  exact Hall.val_pack_of_accurate _ _ accurate h.val k.val

lemma Sharp.prod (h : s.Sharp x) (k : s.Sharp y) : s.Sharp (x.prod y) :=
  sharp_of_cell _ (h.val_prod k)

lemma Sharp.cell_prod (h : s.Sharp x) (k : s.Sharp y) :
    s.cell x ⊠ s.cell y = s.cell (x.prod y) :=
  Zone.ext ((h.val_prod k).trans (h.prod k).val.symm)

lemma display_prod_eq (h : s.display x = s.display x') (k : s.display y = s.display y') :
    s.display (x.prod y) = s.display (x'.prod y') := by
  rw [display_prod,display_prod,Scroll.pack,Scroll.pack, Scroll.lat_rescale,Scroll.lat_rescale,
    accurate.congr accurate h k]

lemma call_prod (s : Screen m) (x x' : Track X) (y : Track Y) :
    call (s.display (x.prod y)) (s.display (x'.prod y)) =
      call (s.display x) (s.display x') := by
  rw [display_prod,display_prod,Scroll.pack,Scroll.pack, Scroll.lat_rescale,Scroll.lat_rescale,
    call_equal_scale (Reg.bulk_prod _ _).symm]
  exact Scroll.CompatibleFactors.call_prod _ (.briq ..) (.briq ..)

lemma InFrame.call_prod (h : s.InFrame x) (h' : s.InFrame x') (k : s.InFrame y) :
    ShiftedLattice.call (s.view (x.prod y)) (s.view (x'.prod y)) =
      ShiftedLattice.call (s.view x) (s.view x') := by
  funext r
  apply (HeightGroup.strictMono_liftH (H := OAI.Analysis.RealGerm s.C.U)).injective
  rw [(h.prod k).call (h'.prod k), h.call h', Screen.call_prod]

lemma InFrame.dist_prod (h : s.InFrame x) (h' : s.InFrame x') (k : s.InFrame y) :
    dist (s.view (x.prod y)) (s.view (x'.prod y)) = dist (s.view x) (s.view x') :=
  GHZ.dist_eq_of_call (h.call_prod h' k) (h'.call_prod h k)

section
variable (s)
open Track

lemma display_diag (a : ι → ℝ) (ha) :
    s.display (curtain X a a ha ha) = s.display (wire X a ha) :=
  lat_dub _ (.of_forall fun _ => TileEquivalent.diag _)

lemma display_curtain_prod (a b : ι → ℝ) (ha hb) :
    s.display ((curtain X a b ha hb).prod (curtain Y a b ha hb)) =
      s.display (curtain (X ◇ Y) a b ha hb) :=
  lat_dub _ (.of_forall fun _ => TileEquivalent.prod_curtain ..)

lemma display_wire_prod (a : ι → ℝ) (ha) :
    s.display ((wire X a ha).prod (wire Y a ha)) =
      s.display (wire (X ◇ Y) a ha) := by
  rw [← display_prod_eq (s.display_diag ..) (s.display_diag ..),
    display_curtain_prod,display_diag]

end

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Screen
