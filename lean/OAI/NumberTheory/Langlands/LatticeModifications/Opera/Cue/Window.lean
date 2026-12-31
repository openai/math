module

public import OAI.NumberTheory.Langlands.LatticeModifications.Opera.Pin
import OAI.NumberTheory.Langlands.LatticeModifications.CrownTwilight

/-!
# Cue window

Cue precision scales are directed on a nonempty window.
With fixed polynomials possible at the two pivot pins,
exchange cues are cofinal.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

namespace Opera

open FieldSetup Scope.Quake
open Supply

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p}


namespace Cue

variable {s : Sunset l} {u v w : Cue l} {q q' : l.Quake}

structure Below (u v : Cue l) : Prop where
  sunset : v.sunset = u.sunset
  le (i) : (u.pin i).N ≤ (v.pin i).N

lemma Below.refl (u : Cue l) : u.Below u := ⟨rfl, fun _ => le_rfl⟩

lemma Below.trans (a : u.Below v) (b : v.Below w) : u.Below w :=
  ⟨b.sunset.trans a.sunset, fun i => (a.le i).trans (b.le i)⟩

def Window (s : Sunset l) (q : l.Quake) : Set (Cue l) :=
  {u | u.sunset = s ∧ u.Fits q}

lemma window_iff :
    u ∈ Window s q ↔ u.sunset = s ∧ ∀ i, (u.pin i).Fits s (q.tag i) := by
  constructor
  · rintro ⟨rfl,e⟩; exact ⟨rfl,(fits_iff ..).mp e⟩
  · rintro ⟨rfl,e⟩; exact ⟨rfl,(fits_iff ..).mpr e⟩

lemma bank_window (s : Sunset l) (q : l.Quake) (d) :
    Window s (q.bank d) = Window s q := rfl

lemma window_directed (s : Sunset l) (q : l.Quake) :
    DirectedOn Below (Window s q) := by
  intro u a v b
  rw [window_iff] at a b
  let w : Cue l := ⟨s, fun i => if (u.pin i).N ≤ (v.pin i).N then v.pin i else u.pin i⟩
  refine ⟨w, window_iff.mpr ⟨rfl, ?_⟩, ⟨a.1.symm, ?_⟩, ⟨b.1.symm, ?_⟩⟩
  · intro i; dsimp [w]; split
    · exact b.2 i
    · exact a.2 i
  · intro i; dsimp [w]; split
    · assumption
    · exact le_rfl
  · intro i; dsimp [w]; split
    · exact le_rfl
    · rename_i h; exact le_of_not_ge h

def pale (s : Sunset l) : Cue l := ⟨s, fun _ => Pin.pale l⟩

lemma pale_below (e : u.sunset = s) : (pale s).Below u :=
  ⟨e, fun _ => Pin.one_le _⟩

lemma window_nonempty : (Window s q).Nonempty ↔ (pale s).Fits q := by
  constructor
  · rintro ⟨u,rfl,e⟩
    rw [fits_iff] at *
    exact fun i => (e i).pale
  · exact fun e => ⟨_,rfl,e⟩

/-- Tag criterion at a pivot exchange. -/
structure Illuminates (s : Sunset l) (q : l.Quake) (b : q.shape.Pivot) : Prop where
  x : s.Taggable (q.tag (.inl b.x))
  y : s.Taggable (q.tag (.inl b.y))
  div : q.Divided

lemma split_of_exact {b : q.shape.Pivot} (a : u.Fits q) (hd : q.Divided)
    (nx : (u.pin (.inl b.x)).N = ⊤) (ny : (u.pin (.inl b.y)).N = ⊤) :
    u.Splits q b := by
  rw [fits_iff] at a
  have x := Pin.tagged_of_exact (a _) nx
  have y := Pin.tagged_of_exact (a _) ny
  obtain ⟨i,j,adj,ne⟩ := hd.resolve_left b.not_ordinary
  obtain ⟨rfl,rfl⟩ := b.at adj
  rw [x.coeff0,y.coeff0,norm_neg,norm_neg] at ne
  obtain ⟨e,p,r,h⟩ := l.field.locate_split u.sunset.small x.1 y.1 ne
  refine ⟨⟨e,p,r,h,?_,?_⟩,nx,ny⟩
  · intro _ m; cases ((Eq.symm nx).trans m)
  · intro _ m; cases ((Eq.symm ny).trans m)

lemma Illuminates.cofinal {b : q.shape.Pivot} (h : Illuminates s q b)
    (a : u ∈ Window s q) :
    ∃ v ∈ Window s q, u.Below v ∧ v.Splits q b := by
  classical
  let v : Cue l :=
    ⟨s, fun i => if s.Taggable (q.tag i) then Pin.facsimile s (q.tag i) else u.pin i⟩
  rw [window_iff] at a
  have e : v ∈ Window s q := by
    refine window_iff.mpr ⟨rfl, fun i => ?_⟩
    dsimp [v]; split
    · exact Pin.fits_facsimile.mpr (by assumption)
    · exact a.2 i
  refine ⟨v,e,⟨a.1.symm,?_⟩, split_of_exact e.2 h.div ?_ ?_⟩
  · intro i; dsimp [v]; split
    · exact le_top
    · exact le_rfl
  · dsimp [v]; rw [ite_eq_left h.x]; rfl
  · dsimp [v]; rw [ite_eq_left h.y]; rfl

lemma pale_match (s : Sunset l) {z} (r : Rotate z q false q' false)
    (h : q.SoundWave) (h' : q'.SoundWave) :
    (r.rotor h).Match ((pale s).A q h) ((pale s).A q' h') := by
  refine ⟨(r.rotor h).mild_last (r.last h), ?_, ?_⟩
  · intro i
    exact (zero_pow ((r.rotor h).scale i).pos.ne').symm
  · intro i n e
    cases e
    refine ⟨1,rfl,?_⟩
    rw [mul_one]
    exact ((r.rotor h).scale i).pos

lemma pale_fits_turn (eu : (pale s).Fits q) {z} (r : Rotate z q false q' false) :
    (pale s).Fits q' :=
  window_nonempty.mp ⟨_,rfl,eu.twirl r⟩

end Cue
end Opera
end OAI.NumberTheory.Langlands.LatticeModifications
