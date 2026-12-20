/- Changed for OAI.NumberTheory.EllipticRank. -/
module
public import OAI.NumberTheory.RankCircuits.Crystal.Ballad
public import OAI.NumberTheory.RankCircuits.Crystal.Folksong
public import OAI.NumberTheory.RankCircuits.Rocket.Beam

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open NSA

open Growth ScaleSeq Square Igneous HX
set_option synthInstance.maxSize 4096

variable (z : Archive)

open Arena Tunnel
variable [PlaceAPI] [Rails] [z.Ukulele]
variable {s : Slot} {l : Low s}

open Crystal.Deck Hearth Dynamo Harp
variable [z.Printer]

open Stencil

/-- Voice price for a source stem. -/
def verse (X : z.Z.Pt) (a : Row) (t : ℝˢ) (k : Stencil) :=
  (z.harp.dense (stem z.E a t k) X).val

/-- Riff at a target stem. -/
def Song (Y : (z.Pool s).Pt) (b : Row) (w : ℝˢ) (k : Stencil) :=
  z.Riff Y (rod z.E b k) (rate k z.E b w)

variable {z} {X : z.Z.Pt} {Y : (z.Pool s).Pt}
variable {a a' b b' : Row} {t t' w w' c k P : ℝˢ} {p : Permit}

omit [Rails] [z.Printer] [z.Ukulele] in
private lemma voice {i} (hs : z.Song Y b w i P)
    (hw : |w| ≤ clockCap) (size : Sized i) (sp : Harp.Sparse k) :
    ((z.poolHarp s).band sp.audible (stem z.E b w i) Y).val ≤ₐ[gS.v] P := by
  rw [stem_eq _ _ hw size]
  exact hs.1 sp _

omit [Rails] [z.Printer] [z.Ukulele] in
private lemma coda {i} (hs : z.Song Y b w (axis i) P) (j) :
    (z.poolHarp s).note (tiltNote (peg z.E b i) j) Y = 0 := by
  rw [← axis_rod]
  exact hs.2 j

omit [Rails]

theorem concert_one (hot : z.Fired p (.burn (.one a t) c) X)
    (hw : |w| ≤ clockCap)
    (songs : ∀ i, Sound gS i → z.Song Y b w i (z.verse X a t i))
    (sp : Harp.Sparse k) :
    (z.poolHarp s).band sp.audible ((Tag.burn (.one b w) c).score z.E) Y ≤
      gS.res (z.harp.cost (.burn (.one a t) c) X).val := by
  have : Relief (z.harp.cost (.burn (.one a t) c) X)
      ((z.poolHarp s).band sp.audible ((Tag.burn (.one b w) c).score z.E) Y) := by
    apply Instrument.relief_burn
    · intro _ _ h i j
      obtain ⟨rfl,rfl⟩ := (Fuel.has_one ..).mp h
      exact coda (songs _ (axis_sound ..)) j
    · intro i hi
      simp only [Instrument.lyric,Fuel.total_one]
      exact voice (songs i hi) hw hi.sized sp
  obtain ⟨_,_,h⟩ := hot
  rtrop [Charged.charge_tracks (z:=z) h]

theorem concert_two (hot : z.Fired p (.burn (.pair a t a' t') c) X)
    (hw : |w| ≤ clockCap) (hw' : |w'| ≤ clockCap)
    (songs : ∀ i, Sound gS i → ∃ P P',
      z.Song Y b w i P ∧ z.Song Y b' w' i P' ∧
      P + P' ≤ₐ[gS.v] z.verse X a t i + z.verse X a' t' i)
    (sp : Harp.Sparse k) :
    (z.poolHarp s).band sp.audible ((Tag.burn (.pair b w b' w') c).score z.E) Y ≤
      gS.res (z.harp.cost (.burn (.pair a t a' t') c) X).val := by
  have : Relief (z.harp.cost (.burn (.pair a t a' t') c) X)
      ((z.poolHarp s).band sp.audible ((Tag.burn (.pair b w b' w') c).score z.E) Y) := by
    apply Instrument.relief_burn
    · intro _ _ h i j
      obtain ⟨_,_,e,f,-⟩ := songs (axis i) (axis_sound ..)
      rcases (Fuel.has_pair ..).mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact coda e j
      exact coda f j
    · intro i hi
      simp only [Instrument.lyric,Fuel.total_pair]
      obtain ⟨_,_,e,f,g⟩ := songs i hi
      unfold verse Instrument.dense at g
      rtrop only [voice e hw hi.sized sp,voice f hw' hi.sized sp,g]
  obtain ⟨_,_,h⟩ := hot
  rtrop [Charged.charge_tracks (z:=z) h]

end OAI.NumberTheory.RankCircuits.Archive
