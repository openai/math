module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Ordinary
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Layout
import OAI.NumberTheory.Langlands.MeadowOpen
import OAI.NumberTheory.Langlands.AG.CoreAffine
import OAI.NumberTheory.Langlands.LatticeModifications.JetLift

/-!
# The full atlas is affine
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
open Ink

variable {R : Roster} {S : Shape R} {A B : R.Alg}

lemma forget_separates {x y : S.atlas ⊤ A}
    (h : ∀ l : ℕ, (S.forget (show (l : ℕ∞) ≤ ⊤ from le_top)).app x =
      (S.forget le_top).app y) : x = y := by
  apply write_inj
  ext b e i j d hd
  have he := congrArg write (h (d+1))
  change write (Matrices.map (JetRing.lower _) x) = write (Matrices.map (JetRing.lower _) y) at he
  erw [write_map,write_map] at he
  have hp : (d : ℕ∞) < (↑(d+1:ℕ) : ℕ∞) := Nat.cast_lt.mpr (Nat.lt_succ_self d)
  rw [← JetRing.coeff_lower le_top _ d hp,
    ← JetRing.coeff_lower le_top (write y b e i j) d hp]
  exact congrArg (fun z => (z b e i j).coeff d hp) he

private abbrev Aer (S : Shape R) (A : R.Alg) := S.Entry × ℕ → A

private def dec (v : Aer S A) : S.Ink (JetRing R.p ⊤ A) :=
  fun b e => Matrix.of fun i j => JetRing.mk R.p (fun d _ => v (⟨b,e,i,j⟩,d))

private def enc (x : S.Ink (JetRing R.p ⊤ A)) : Aer S A
  | (⟨b,e,i,j⟩,d) => (x b e i j).coeff d (by simp)

private lemma dec_enc (x : S.Ink (JetRing R.p ⊤ A)) : dec (enc x) = x := by
  ext b e i j d hd
  exact JetRing.coeff_mk ..

private lemma enc_dec (v : Aer S A) : enc (dec v) = v := by
  funext ⟨⟨b,e,i,j⟩,d⟩
  exact JetRing.coeff_mk _ _ (by simp)

private lemma enc_inj : Function.Injective (enc (S := S) (A := A)) :=
  Function.LeftInverse.injective dec_enc

private lemma enc_map (f : A →+* B) (x : S.Ink (JetRing R.p ⊤ A)) :
    enc (Ink.map (JetRing.map f) x) = f ∘ enc x := by
  funext ⟨⟨b,e,i,j⟩,d⟩
  exact JetRing.coeff_map _ _ _ (by simp)

private lemma map_dec (f : A →+* B) (v : Aer S A) :
    Ink.map (JetRing.map f) (dec v) = dec (f ∘ v) :=
  enc_inj (by rw [enc_map,enc_dec,enc_dec])

variable (S)

private def skylark : S.table ⊤ ⟶ AffSpace (pt R.k) (S.Entry × ℕ) where
  app x := ((),enc (write x))
  naturality f x := Prod.ext rfl (by
    change enc (write (Matrices.map (JetRing.map f.hom.toRingHom) x)) = _
    erw [write_map,enc_map]; rfl)

lemma table_top_affine : IsAffine (S.table ⊤) := by
  refine (aff_open_of_unit (skylark S) (affSpacePt_isAffine _)
    (fun e => write_inj (enc_inj (congrArg Prod.snd e))) ?_).1
  intro A z
  have hp : 0 < (⊤ : ℕ∞) := by simp
  refine ⟨JetRing.residue hp (tint (dec z.2)), ?_⟩
  intro B f
  change _ ↔ IsUnit (f.hom.toRingHom _)
  rw [← JetRing.residue_map, map_tint,map_dec,← JetRing.isUnit_iff,← write_range]
  constructor
  · rintro ⟨x,e⟩
    refine ⟨x, enc_inj ?_⟩
    rw [enc_dec]
    exact congrArg Prod.snd e
  · rintro ⟨x,e⟩
    exact ⟨x, Prod.ext rfl ((congrArg enc e).trans (enc_dec _))⟩

instance : IsIso (S.script ⊤) :=
  S.table_top_affine.isIso_corePerfection _

lemma affine_top : IsAffine (S.atlas ⊤) := by
  obtain ⟨_,⟨e⟩⟩ := S.table_top_affine.perfection R.p
  exact ⟨_,⟨e ≪≫ (asIso (S.script ⊤)).symm⟩⟩

private def jay : S.castle ⊤ ⟶ AffSpace (pt R.k) (S.Entry × ℕ) where
  app x := ((),enc (draw x.val))
  naturality f x := Prod.ext rfl (by
    change enc (draw (Changes.map (JetRing.map f.hom.toRingHom) x.val)) = _
    rw [draw_map,enc_map]; rfl)

lemma castle_top_affine : IsAffine (S.castle ⊤) := by
  refine (aff_open_of_unit (jay S) (affSpacePt_isAffine _) ?_ ?_).1
  · intro A x y e
    exact Subtype.ext (draw_inj x.property y.property (enc_inj (congrArg Prod.snd e)))
  intro A z
  have hp : 0 < (⊤ : ℕ∞) := by simp
  refine ⟨JetRing.residue hp (tint (near (S.tagsOrd ⊤ 0) (dec z.2))), ?_⟩
  intro B f
  change _ ↔ IsUnit (f.hom.toRingHom _)
  rw [← JetRing.residue_map, map_tint,map_near _ (S.tagsOrd_map ⊤ 0 0 f (fun _ => map_zero f.hom)),
    map_dec,← JetRing.isUnit_iff,← draw_range]
  constructor
  · rintro ⟨x,e⟩
    exact ⟨x.val,x.property, enc_inj (by rw [enc_dec]; exact congrArg Prod.snd e)⟩
  · rintro ⟨x,h,e⟩
    exact ⟨⟨x,h⟩, Prod.ext rfl ((congrArg enc e).trans (enc_dec _))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
