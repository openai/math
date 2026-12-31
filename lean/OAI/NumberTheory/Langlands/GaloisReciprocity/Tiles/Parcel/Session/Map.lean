module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Session.Cluster
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.WindowOps
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.LayoutOps

/-!
# Maps: a common road, with two possible levels for the high side
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open Logic.Langlands.Pulse Real Stage

namespace Session

open Analysis.Langlands


variable [Scope] [Clock] [Scene]
open Scene Site

/-- Working slot. -/
structure FieldOK (b : ∀ [Tick], Band) extends Window b where
  fits : Often (FitsBand F b)

lemma FieldOK.bench {b : ∀ [Tick], Band} (h : FieldOK b) (s : ∀ [Tick], Side) :
    Bench L.toMill s b := world.bench h.toWindow s

lemma make_field {b : ∀ [Tick], Band} (w : Window b) (time : Often (|b.t| ≤ F))
    (mass : Often (|log b.m| ≤ F)) : FieldOK b := by
  have g : Often (0 < b.w) := w.good.imp fun h => h.wp
  have a : Often (exp (-F) ≤ b.w) := by pace [rt,w.width,g]
  exact ⟨w,((w.good.and time).and (mass.and a)).imp fun ⟨⟨x,y⟩,z,p⟩ => ⟨x,y,z,p⟩⟩

def ground : Band := ⟨0,1/20,1⟩
abbrev lo [Tick] (i : Row) := ground.cell i

omit [Scene] in
lemma ground_window : Window ground :=
  ⟨.pure (by intro; unfold ground; constructor <;> norm_num),
    show Moderate rate (glim ((1/20)⁻¹)) from by pace [rich]⟩

lemma road : Journey L.toMill .low ground := world.travel ground_window _

omit [Scene] in
lemma bound_lo : Often (∀ i, |(lo i).t| ≤ 1) :=
  ground_window.good.imp fun h i => by
    have w := h.within i
    exact abs_le.mpr ⟨le_trans (by norm_num [ground]) w.left,
      (le_add_of_nonneg_right (h.cell i).wp.le).trans (w.right.trans (by norm_num [ground]))⟩

omit [Scene] in
lemma lo_t (i : ∀ [Tick], Row) : Often (|(lo i).t| ≤ 1) :=
  bound_lo.imp fun h => h i

lemma lo_ok (i : ∀ [Tick], Row) : FieldOK (lo i) :=
  make_field (ground_window.row i) (by pace [lo_t i,hT]) (show Often (|log 1| ≤ F) from by pace [hT])

variable [Site]

lemma center_big : Huge (glim G) := by pace [center,hT]

inductive Level
| main
| aux

def altitude [Tick] (d : Level) : Band := ⟨G,1/20, match d with
  | .main => exp G / √T
  | .aux => √T⟩

abbrev hi [Tick] (d : Level) (i : Row) := (altitude d).cell i

lemma altitude_window (d : Level) : Window (altitude d) := by
  refine ⟨?_,ground_window.width⟩
  have h : Often (0 < T) := by pace [hT]
  pulse [h] with hp
  refine ⟨by norm_num [altitude], by norm_num [altitude], ?_⟩
  cases d <;> dsimp [altitude] <;> positivity

variable (d : Level) (i j : ∀ [Tick], Row)

lemma hi_t : Often (G ≤ (hi d j).t ∧ (hi d j).t ≤ G + 1) :=
  (altitude_window d).good.imp fun h =>
    ⟨(h.within j).left, (le_add_of_nonneg_right (h.cell j).wp.le).trans
      ((h.within j).right.trans (add_le_add le_rfl (by norm_num [altitude])))⟩

lemma hi_ok : FieldOK (hi d j) := by
  refine make_field ((altitude_window d).row j) (by pace [hi_t d j,center,hT]) ?_
  change Often (|log (altitude d).m| ≤ F)
  cases d <;> dsimp only [altitude] <;> pace [center,hT]

lemma tunnel : Tunnel .low ground (altitude d) := by
  constructor
  · change Negligible fuel (glim (exp 0 * 1 / (altitude d).m))
    cases d <;> dsimp only [altitude] <;> pace [ft,center]
  · change Negligible fuel (glim (exp (-G) * (altitude d).m / 1))
    cases d <;> dsimp only [altitude] <;> pace [ft,center]

lemma width : Often ((lo i).w = (hi d j).w ∧ (lo i).w ≤ 1/20) :=
  .pure (by
    intro
    exact ⟨rfl, div_le_self (by norm_num [ground]) Band.row_one⟩)

abbrev atlas [Tick] := zoneSet G

lemma fast : Fast L.toMill .low .high (lo i) (hi d j) atlas := by
  have h := altitude_window d
  have g := world.link (tunnel d) ground_window h
  have f := g.fastRow road h.good ((hi_ok d j).bench _) (h.good.imp fun g => g.within j) i
  simp only [Band.gap, altitude, ground, sub_zero] at f
  exact f

lemma valid_atlas : Often (∀ p ∈ atlas, M.good p ∧ log p.val ≤ F) := by
  have h : Often (2 + G ≤ F) := by pace [hT,center]
  pulse [world.good_zone center_big,h] with g h
  intro p hp
  have z := (mem_zoneSet ..).mp hp
  exact ⟨g _ z, (sub_le_iff_le_add.mp (abs_le.mp z).2).trans h⟩

def Route (p : ∀ [Tick], Nat.Primes) := Often (p ∈ atlas)

variable {p : ∀ [Tick], Nat.Primes}

lemma Station.route (s : Station p) : Route p := s.zone.imp fun z => (mem_zoneSet ..).mpr z
lemma Route.zone (r : Route p) : Often (zone G p) :=
  Often.imp r fun h => (mem_zoneSet ..).mp h
lemma Route.valid (r : Route p) : Often (M.good p ∧ log p.val ≤ F) :=
  (valid_atlas.and r).imp fun ⟨g,h⟩ => g _ h

end Session

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
