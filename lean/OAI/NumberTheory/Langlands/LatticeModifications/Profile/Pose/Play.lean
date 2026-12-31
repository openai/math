module

public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Cast
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Strike
public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.MapFramed

/-!
# Playing a frame (mosaic strike and auxiliary moves)
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Profile

set_option autoImplicit false

open Mosaic Module

variable {n : ℕ} {E : Type} {P : Profile n E} {a : Mosaic P.word}
  {A B R : Type} [CommRing A] [CommRing B] [CommRing R]


namespace Pose

variable (l : a.Levels)

/-- Like the sheet, but with auxiliary coefficients. -/
def script (p : P.Pose a A) : P.VertexData A :=
  (fun
    | .inl i => (a.sheet l p.1).before (.inl i)
    | .inr i => fun _ => p.2 i,
   (a.sheet l p.1).last)

lemma script_map (f : A →+* B) (p : P.Pose a A) :
    VertexData.map f (script l p) = script l (Pose.map f p) := by
  apply VertexData.ext
  · rintro (i|i)
    · exact congrArg (fun v => v.before (.inl i)) (a.sheet_map l p.1 f)
    · rfl
  · have e := congrArg VertexData.last (a.sheet_map l p.1 f)
    exact e

variable [Algebra A R] (D : Tags P A R) (z : Rˣ) (h : ∀ i, D.z i = z)

/-- Play script as a frame. The lat part is definitionally that of the original strike. -/
def play (h : ∀ i, D.z i = z) (p : P.Pose a A) : D.Framed where
  data := script l p
  close := 1
  lang := (a.strike l D z (fun i => h (.inl i)) p.1).lang

lemma play_data (p : P.Pose a A) : (play l D z h p).data = script l p := rfl

lemma play_close (p : P.Pose a A) : (play l D z h p).close = 1 := rfl

lemma play_strike (p : P.Pose a A) :
    (play l D z h p).string.lat = (a.strike l D z (fun i => h (.inl i)) p.1).string.lat := rfl

lemma play_lat (p : P.Pose a A) (v) :
    (play l D z h p).string.lat v =
      Coset.mk A (a.face l (a.sendBases (algebraMap A R) p.1) z v) := by
  rw [play_strike, strike_lat]

lemma play_aux (p : P.Pose a A) (i : P.Aux) :
    (play l D z h p).string.aux i =
      Coset.mk A (Gauge.map (algebraMap A R) (fun _ => p.2 i) * (P.step (.inr i)).diag z) := by
  rw [Tags.Framed.string_aux, Tags.Framed.auxFrame_eq, h]
  rfl

lemma play_map {S : Type} [CommRing S] [Algebra B S]
    (D' : Tags P B S) (z' : Sˣ) (h' : ∀ i, D'.z i = z')
    (f : D.Hom D') (p : P.Pose a A) :
    (play l D z h p).map f = play l D' z' h' (Pose.map f.base p) := by
  apply Tags.Framed.ext
  · rw [Tags.Framed.map_data, play_data, play_data, script_map]
  · rw [Tags.Framed.map_close, play_close, play_close, map_one]

lemma exists_play (x : D.String) (g : a.Bases A)
    (hx : x.lat = (a.strike l D z (fun i => h (.inl i)) g).string.lat) :
    ∃ p, x = (play l D z h p).string := by
  choose k hk using fun i => (Step.modifies_mk ..).mp (x.auxMod i)
  refine ⟨(g, fun i => k i ()), Tags.String.ext ?_ ?_⟩
  · rw [hx, play_strike]
  · funext i
    rw [play_aux, ← hk i, one_mul, h]
