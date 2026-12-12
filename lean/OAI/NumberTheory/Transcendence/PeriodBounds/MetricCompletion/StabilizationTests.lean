module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.LookupBound
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.BitRotation
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.BitTests
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.RowStatistics

/-!
# Pinning an arena

The thermal arena at the bottom limit and replica scale. Data of an
arena **realization**, identifying each space by a specified isometry
onto the parallel set. Used also as backing (hence precise pins on all
operations). The solution side will show this data exists.

See D2.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Reel
open scoped Alphabet

variable [OperatorBounds] [Stabilize.{1,1}] [Digit] (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)] [NegligiblePermutation]

abbrev skein : TemperatureCalibration (Dome F.C F.Bin) :=
  Dome.skein _ _ F.allows_digit

/-- Reading on a page. Parameters bottom, low top and raised top, in
arena temperature units. -/
def meter (n : ℕ) {X Y : Type} [Alphabet X] (f : X → Y) (b l t : ℝ) :
    Dome F.C F.Bin (F.page n X) :=
  F.skein.read (F.sites n) f (F.k*b) (F.k*l) (F.k*t)

variable [∀ A, WSpace (Dome F.C F.Bin A)] [PreservesInterpolation (Dome F.C F.Bin)]

structure Record where
  A : Arena
  embed {X : Type} [Alphabet X] (x : A X) : F.room (F.old X)
  dist_embed {X} [Alphabet X] (x y : A X) :
    dist (embed x) (embed y) = dist x y
  wMap_embed {X} [Alphabet X] : WMap (embed (X := X))
  range_embed (X) [Alphabet X] :
    Set.range (embed (X := X)) = (F.beamLine X).parallel

  embed_pack {X Y} [Alphabet X] [Alphabet Y] (x : A X) (y : A Y) :
    embed (x ⊠ y) = run (F.oldZip X Y) (embed x ⊠ embed y)
  embed_run {X Y} [Alphabet X] [Alphabet Y] (e : X ≃ Y) (x : A X) :
    embed (run e x) = run (F.oldMap e) (embed x)
  embed_anchor (X) [Alphabet X] (t : ℝ) :
    embed (A.anchor X t) = F.beam X t
  paint_read (n : ℕ) {X Y} [Alphabet X] (f : X → Y) (t : ℝ) :
    F.Paint n (fun j => F.meter n f (F.bottom j) 0 (max 0 t)) (embed (A.read f t))
  embed_flip {X Y} [Alphabet X] [Alphabet Y] (n : ℕ) (x : A (X × Y)) :
    embed (A.flipPair n x) =
      wind (Nat.zero_le n) (Nat.zero_le n) (F.oldZip X Y) (embed x)

structure Registry extends Record F where
  [flare : A.FlagInterpolation]
  [fold : A.Fold]
  embed_refold {X} [Alphabet X] (n : ℕ) (x : A (X × X)) :
    embed (Arena.refold n x) =
      emit (Nat.zero_le n) (run (invG (F.oldZip X X)) (embed x))

namespace Record

variable {F} (r : F.Record)
variable {X : Type} [Alphabet X]

lemma isometry_embed : Isometry (r.embed (X := X)) :=
  Isometry.of_dist_eq r.dist_embed

lemma embed_injective : Function.Injective (r.embed (X := X)) :=
  r.isometry_embed.injective

lemma parallel (x : r.A X) : r.embed x ∈ (F.beamLine X).parallel :=
  r.range_embed X ▸ Set.mem_range_self x

lemma seekable {p : F.room (F.old X)} (h : p ∈ (F.beamLine X).parallel) :
    ∃ x : r.A X, r.embed x = p :=
  show p ∈ Set.range r.embed from r.range_embed X ▸ h

def seek {p : F.room (F.old X)} (h : p ∈ (F.beamLine X).parallel) : r.A X :=
  (r.seekable h).choose

lemma embed_seek {p : F.room (F.old X)} (h : p ∈ (F.beamLine X).parallel) :
    r.embed (r.seek h) = p :=
  (r.seekable h).choose_spec

lemma map_anchorLine : (r.A.anchorLine X).map r.isometry_embed = F.beamLine X :=
  Line.ext (r.embed_anchor X)

lemma embed_shift (x : r.A X) (t : ℝ) :
    r.embed (r.A.shift x t) = (F.beamLine X).shift t (r.embed x) := by
  rw [← r.map_anchorLine, Line.shift_map, r.A.shift_def]

lemma length (x : r.A X) :
    r.A.length x = -(F.beamLine X).pos.bus (r.embed x) := by
  rw [r.A.length_def, ← r.map_anchorLine]
  exact congrArg Neg.neg ((r.A.anchorLine X).pos.bus_map r.isometry_embed x).symm

variable (X) in
lemma paint_anchor (n : ℕ) (t : ℝ) :
    F.Paint n (fun j => F.flask n X (F.bottom j) t) (r.embed (r.A.anchor X t)) := by
  rw [r.embed_anchor]
  exact F.paint_beam X n t

lemma paint_read_of_nonneg (n : ℕ) {Y : Type} (f : X → Y) {t : ℝ} (h : 0 ≤ t) :
    F.Paint n (fun j => F.meter n f (F.bottom j) 0 t) (r.embed (r.A.read f t)) := by
  simpa only [max_eq_right h] using r.paint_read n f t

end Record

end OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput
