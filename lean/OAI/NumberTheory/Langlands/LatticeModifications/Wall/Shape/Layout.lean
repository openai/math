module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Court
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Ink
public import OAI.NumberTheory.Langlands.AG.AffSpace.Basic
import OAI.NumberTheory.Langlands.LatticeModifications.JetLift

/-!
# Ordinary scalar coordinates at finite level

`glyph`, `hand` give coordinates in ordinary affine spaces.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape

variable {R : Roster} {S : Shape R} {l : ℕ} {A B : R.Alg}

namespace Ink

def code (x : S.Ink (JetRing R.p l A)) : S.Full l → A
  | (⟨b,e,i,j⟩,d) => (x b e i j).coeff d (by simp)

def decode (v : S.Full l → A) : S.Ink (JetRing R.p l A) :=
  fun b e => Matrix.of fun i j =>
    JetRing.mk R.p (fun d hd => v (⟨b,e,i,j⟩,⟨d,by simpa using hd⟩))

lemma code_decode (v : S.Full l → A) : code (decode v) = v := by
  funext ⟨⟨b,e,i,j⟩,d⟩
  exact JetRing.coeff_mk _ _ (by simp)

lemma decode_code (x : S.Ink (JetRing R.p l A)) : decode (code x) = x := by
  ext b e i j d hd
  exact JetRing.coeff_mk ..

lemma code_injective :
    Function.Injective (code : S.Ink (JetRing R.p l A) → _) :=
  Function.LeftInverse.injective decode_code

lemma code_map (f : A →+* B) (x : S.Ink (JetRing R.p l A)) :
    code (map (JetRing.map f) x) = f ∘ code x := by
  funext ⟨⟨b,e,i,j⟩,d⟩
  exact JetRing.coeff_map _ _ _ (by simp)

lemma map_decode (f : A →+* B) (v : S.Full l → A) :
    map (JetRing.map f) (decode v) = decode (f ∘ v) :=
  code_injective (by rw [code_map, code_decode, code_decode])

end Ink

open Ink

def glyph (S : Shape R) (l : ℕ) : S.table l ⟶ AffSpace (pt R.k) (S.Full l) where
  app x := ((),code (write x))
  naturality f x := Prod.ext rfl (by
    change code (write (Matrices.map (JetRing.map f.hom.toRingHom) x)) = _
    erw [write_map,code_map]; rfl)

def hand (S : Shape R) (l : ℕ) : S.court l ⟶ AffSpace S.inputsOrd (S.Full l) where
  app x := (x.q,code (draw x.actor))
  naturality f x := Prod.ext rfl (by
    change code (draw (Changes.map (JetRing.map f.hom.toRingHom) x.actor)) = _
    rw [draw_map,code_map]; rfl)

@[reassoc (attr := simp)] lemma hand_π : S.hand l ≫ AffSpace.π .. = S.courtBase l := rfl

lemma glyph_injective :
    Function.Injective ((S.glyph l).app (A:=A)) :=
  fun _ _ h => write_inj (code_injective (congrArg Prod.snd h))

lemma hand_injective :
    Function.Injective ((S.hand l).app (A:=A)) := by
  rintro ⟨q,a,ha⟩ ⟨r,b,hb⟩ h
  obtain rfl : q = r := congrArg Prod.fst h
  exact Dancer.ext rfl (draw_inj ha hb (code_injective (congrArg Prod.snd h)))

def hue (x : JetRing R.p l A) : A :=
  if h : 0 < (l : ℕ∞) then JetRing.residue h x else 1

lemma unit_hue (x : JetRing R.p l A) : IsUnit (hue x) ↔ IsUnit x := by
  unfold hue
  split
  · exact (JetRing.isUnit_iff ..).symm
  · have : l = 0 := by simp_all
    subst l
    rw [show x = 1 from JetRing.ext (by simp)]
    simp

lemma map_hue (f : A →+* B) (x : JetRing R.p l A) :
    f (hue x) = hue (JetRing.map f x) := by
  unfold hue
  split
  · exact (JetRing.residue_map ..).symm
  · exact map_one _

def glyphTint (z : AffSpace (pt R.k) (S.Full l) A) : A :=
  hue (tint (decode z.2))

def handTint (z : AffSpace S.inputsOrd (S.Full l) A) : A :=
  hue (tint (near (S.tagsOrd l z.1) (decode z.2)))

lemma map_glyphTint (z : AffSpace (pt R.k) (S.Full l) A) (f : A ⟶ B) :
    f (glyphTint z) = glyphTint ((AffSpace ..).map f z) := by
  change f.hom.toRingHom (hue _) = _
  rw [map_hue,map_tint,map_decode]
  rfl

lemma map_handTint (z : AffSpace S.inputsOrd (S.Full l) A) (f : A ⟶ B) :
    f (handTint z) = handTint ((AffSpace ..).map f z) := by
  change f.hom.toRingHom (hue _) = _
  rw [map_hue,map_tint,map_near _ (S.tagsOrd_map l _ (S.inputsOrd.map f z.1) f (fun _ => rfl)),
    map_decode]
  rfl

lemma glyph_range (z : AffSpace (pt R.k) (S.Full l) A) :
    (∃ x, (S.glyph l).app x = z) ↔ IsUnit (glyphTint z) := by
  rw [glyphTint,unit_hue,← write_range]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x,(decode_code ..).symm⟩
  · rintro ⟨x,h⟩
    refine ⟨x,Prod.ext rfl ?_⟩
    change code (write x) = _
    rw [h,code_decode]

lemma hand_range (z : AffSpace S.inputsOrd (S.Full l) A) :
    (∃ x, (S.hand l).app x = z) ↔ IsUnit (handTint z) := by
  rw [handTint,unit_hue,← draw_range]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.actor,x.fit,(decode_code ..).symm⟩
  · rintro ⟨a,ha,h⟩
    refine ⟨⟨z.1,a,ha⟩,Prod.ext rfl ?_⟩
    change code (draw a) = _
    rw [h,code_decode]

def paw (S : Shape R) (l : ℕ) : S.castle l ⟶ AffSpace (pt R.k) (S.Full l) :=
  S.castleIncl l ≫ S.hand l ≫ AffSpace.map (toPt _) _

lemma paw_injective :
    Function.Injective ((S.paw l).app (A:=A)) :=
  fun x y h => Subtype.ext (draw_inj x.property y.property (code_injective (congrArg Prod.snd h)))

def pawTint (z : AffSpace (pt R.k) (S.Full l) A) : A :=
  handTint ((AffSpace.map S.courtZero _).app z)

lemma map_pawTint (z : AffSpace (pt R.k) (S.Full l) A) (f : A ⟶ B) :
    f (pawTint z) = pawTint ((AffSpace ..).map f z) := by
  rw [pawTint,pawTint,Hom.naturality,map_handTint]

lemma paw_range (z : AffSpace (pt R.k) (S.Full l) A) :
    (∃ x, (S.paw l).app x = z) ↔ IsUnit (pawTint z) := by
  rw [pawTint,handTint,unit_hue,← draw_range]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,x.property,(decode_code ..).symm⟩
  · rintro ⟨a,ha,h⟩
    refine ⟨⟨a,ha⟩,Prod.ext rfl ?_⟩
    change code (draw a) = _
    rw [h,code_decode]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
