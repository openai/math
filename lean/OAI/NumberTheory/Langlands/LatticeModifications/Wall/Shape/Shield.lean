module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Ordinary
public import OAI.NumberTheory.Langlands.LatticeModifications.SplitInk
import OAI.NumberTheory.Langlands.LatticeModifications.JetLift

/-!
# Representation and semi-invariant at precision one
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape

open Ink

variable {R : Roster} {S : Shape R} {A B : R.Alg}

def herald (g : S.castle 1 A) : S.Changes A :=
  Changes.map (JetRing.residue zero_lt_one) g.val

lemma herald_fit (g : S.castle 1 A) : (herald g).Fit 0 :=
  Changes.Fit.map g.property _ (fun p => by
    simp [tagsOrd, ZeroCast.eq_zero])

lemma herald_mul (a b : S.castle 1 A) :
    herald (a*b) = herald a * herald b :=
  map_mul (Changes.map (JetRing.residue zero_lt_one)) a.val b.val

lemma herald_one : herald (1 : S.castle 1 A) = 1 :=
  map_one (Changes.map (JetRing.residue (p:=R.p) zero_lt_one))

lemma herald_map (g : S.castle 1 A) (f : A ⟶ B) :
    herald ((S.castle 1).map f g) = Changes.map f.hom.toRingHom (herald g) :=
  congrArg (fun z => Changes.map z g.val)
    (show (JetRing.residue zero_lt_one).comp (JetRing.map f.hom.toRingHom) =
      f.hom.toRingHom.comp (JetRing.residue zero_lt_one) from
      RingHom.ext fun _ => JetRing.residue_map ..)

private lemma residue_bijective :
    Function.Bijective (JetRing.residue (p:=R.p) (R:=A) zero_lt_one) := by
  simp only [Function.Bijective,Function.Injective,Function.Surjective, JetRing.residue_eq]
  constructor
  · intro x y h
    refine JetRing.ext (fun i hi => ?_)
    have : i < 1 := by exact_mod_cast hi
    obtain rfl : i = 0 := by omega
    exact h
  · exact fun a => ⟨JetRing.mk _ (fun _ _ => a), JetRing.coeff_mk ..⟩

lemma herald_injective : Function.Injective (herald (S:=S) (A:=A)) := by
  intro x y h
  replace h := congrArg draw h
  simp only [herald,draw_map] at h
  exact Subtype.ext (draw_inj x.property y.property (funext fun b =>
    MatFamily.map_injective residue_bijective.1 (congrFun h b)))

lemma herald_surjective {a : S.Changes A} (ha : a.Fit 0) :
    ∃ g, herald g = a := by
  obtain ⟨g,hg,h⟩ := Ink.lift (t := S.tagsOrd 1 0)
    ⟨fun x => (JetRing.isUnit_iff zero_lt_one x).mpr⟩ residue_bijective.2
    (fun _ => by simp [tagsOrd, ZeroCast.eq_zero]) ha
  exact ⟨⟨g,hg⟩,h⟩

def shield (g : S.castle 1 A) : (S.Entry → A) →ₗ[A] (S.Entry → A) :=
  unpack.toLinearMap ∘ₗ spinLinear 0 (herald g) ∘ₗ unpack.symm.toLinearMap

lemma shield_apply (g : S.castle 1 A) (v : S.Entry → A) :
    shield g v = unpack (spin 0 (herald g) (unpack.symm v)) := rfl


lemma shield_one (v : S.Entry → A) : shield 1 v = v := by
  rw [shield_apply,herald_one,spin_one,LinearEquiv.apply_symm_apply]

lemma shield_mul (g h : S.castle 1 A) (v : S.Entry → A) :
    shield (g*h) v = shield g (shield h v) := by
  rw [shield_apply,herald_mul,spin_mul (herald_fit g) (herald_fit h),shield_apply,
      shield_apply,LinearEquiv.symm_apply_apply]

lemma shield_map (g : S.castle 1 A) (v : S.Entry → A) (f : A ⟶ B) :
    shield ((S.castle 1).map f g) (f.hom.toRingHom ∘ v) = f.hom.toRingHom ∘ shield g v := by
  rw [shield_apply,herald_map,shield_apply,← unpack_map,map_spin _ (t':=0)
    (fun _ => map_zero _),map_pack]

def crest (g : S.castle 1 A) : S.Entry → A :=
  unpack (draw (herald g))

lemma crest_map (g : S.castle 1 A) (f : A ⟶ B) :
    crest ((S.castle 1).map f g) = f.hom.toRingHom ∘ crest g := by
  rw [crest,herald_map,draw_map,unpack_map]; rfl

lemma crest_mul (g h : S.castle 1 A) : crest (g*h) = shield g (crest h) := by
  rw [crest,herald_mul,shield_apply,crest,LinearEquiv.symm_apply_apply,
    spin_draw (herald_fit _) (herald_fit _)]

lemma crest_injective : Function.Injective (crest (S:=S) (A:=A)) :=
  fun _ _ h => herald_injective (draw_inj (herald_fit _) (herald_fit _) (unpack.injective h))

def motto (v : S.Entry → A) : A :=
  tint (near 0 (unpack.symm v))


lemma motto_map (v : S.Entry → A) (f : A ⟶ B) :
    motto (f.hom.toRingHom ∘ v) = f.hom.toRingHom (motto v) := by
  rw [motto,motto,map_tint,map_near _ (t' := 0) (fun _ => map_zero _),map_pack]

lemma motto_smul (v : S.Entry → A) (c : A) :
    motto (c • v) = c ^ arches S * motto v := by
  rw [motto,map_smul,tint_smul]; rfl

lemma motto_shield (g : S.castle 1 A) (v : S.Entry → A) :
    motto (shield g v) = motto (crest g) * motto v := by
  rw [shield_apply,motto,LinearEquiv.symm_apply_apply,tint_spin,motto,crest,
    LinearEquiv.symm_apply_apply]
  rfl

lemma motto_crest_unit (g : S.castle 1 A) : IsUnit (motto (crest g)) := by
  rw [motto,crest,LinearEquiv.symm_apply_apply]
  exact (draw_range ..).mp ⟨_,herald_fit g,rfl⟩

lemma crest_surjective {v : S.Entry → A} (h : IsUnit (motto v)) :
    ∃ g, crest g = v := by
  obtain ⟨a,ha,e⟩ := (draw_range ..).mpr h
  obtain ⟨g,rfl⟩ := herald_surjective ha
  exact ⟨g, by rw [crest,e,LinearEquiv.apply_symm_apply]⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
