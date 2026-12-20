/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Delta.Engrave

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Growth Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X Y Z : C.Obj}

namespace Hom
variable (f : X ⟶ₕ Y)

def shadow (A : X.Flag) : f.ker.quo.Flag := f.ker.proj_surjective.push A

def energy (A B : X.Flag) : G.R := (f.shadow A).chordSq (f.shadow B)

@[legal] theorem legal_shadow : Legal (@shadow G _ C) := by unfold shadow; legal

@[legal] theorem legal_energy : Legal (@energy G _ C) := by unfold energy; legal

theorem leak_shadow (A B : X.Flag) (t u) :
    ((f.shadow A).cut t).leak ((f.shadow B).cut u) =
      (f.image (A.cut t)).leak (f.image (B.cut u)) := by
  rw [shadow,shadow,Surjective.cut_push,Surjective.cut_push,leak_image,leak_image,
    preimage_image,preimage_image,Sub.proj_ker]

theorem energy_comp {g : Y ⟶ₕ Z} (s : f.Surjective) (A B : X.Flag) :
    g.energy (s.push A) (s.push B) = (g.comp f).energy A B := by
  unfold energy
  pond t u
  simp only [Flag.stain_id,leak_shadow,Surjective.cut_push,image_comp]

theorem energy_eq (s : f.Surjective) (A B : X.Flag) :
    f.energy A B = (s.push A).chordSq (s.push B) := by
  unfold energy
  pond t u
  simp only [Flag.stain_id,leak_shadow,Surjective.cut_push]

theorem energy_id (A B : X.Flag) : (id X).energy A B = A.chordSq B := by
  have h (u : X.Sub) : (id X).image u = u := by ext; simp [mem_image]
  unfold energy
  pond t u
  simp only [Flag.stain_id,leak_shadow,h]

theorem energy_zero (A B : X.Flag) : (0 : X ⟶ₕ Y).energy A B = 0 := by
  unfold energy
  pond t u
  have h (u : X.Sub) : (0 : X ⟶ₕ Y).image u = ⊥ := by ext; simp [mem_image,eq_comm]
  simp [Flag.stain_id,leak_shadow,h]

theorem energy_le {f : X ⟶ₕ Y} {g : X ⟶ₕ Z} (h : g.ker ≤ f.ker) (A B : X.Flag) :
    f.energy A B ≤ g.energy A B := by
  unfold energy
  pond t u
  simp only [Flag.stain_id,leak_shadow,leak_image,preimage_image]
  split
  · exact add_le_add
      (mul_le_mul_of_nonneg_left (Sub.leak_anti_right _ (sup_le_sup_right h _)) zero_le_two)
      (mul_le_mul_of_nonneg_left (Sub.leak_anti_right _ (sup_le_sup_right h _)) zero_le_two)
  · exact le_rfl

theorem fits_shadow {g : Scale} {A : X.Flag} (h : A.Fits g) :
    (f.shadow A).Fits g := h.map f.ker.proj_surjective.cutMap

end Hom
end OAI.NumberTheory.RankCircuits.HX


namespace OAI.NumberTheory.RankCircuits.Square.RadialView
open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {X : C.Obj} {P : RadialView X} {a b : ℝˢ}

structure Fired (P : RadialView X) (g : Scale) (A : X.Flag) : Prop where
  fits : A.Fits g
  split (t : ℝˢ) : P.Split g (A.cut t)

theorem Fired.image {Y : C.Obj} {Q : RadialView Y} {A : X.Flag}
    (h : P.Fired g A) {f : X ⟶ₕ Y} (comm : ∀ t, (Q t).comp f = f.comp (P t))
    (s : f.Surjective) : Q.Fired g (s.push A) where
  fits := h.fits.map s.cutMap
  split t := by rw [s.cut_push]; exact (h.split _).image comm

theorem Fired.smul {A : X.Flag} (h : P.Fired g A) (f : X.Aut)
    (comm : ∀ t, (P t).comp f.hom = f.hom.comp (P t)) :
    P.Fired g (f • A) := h.image comm f.surjective


theorem energy_increment {A B : X.Flag} (on : P.On a b) (gG : g ≤ G)
    (x : P.Fired g A) (y : P.Fired g B) {l r : ℝˢ} (al : a ≤ l) (lr : l ≤ r) :
    (P r).energy A B - (P l).energy A B =ₐ[G.res g.v] (P.slice l r).energy A B := by
  rw [← on.slice_left l,← on.slice_left r]
  unfold Hom.energy
  pond t u
  by_cases e : Piece.Layer.bothSmall (G.res g.v) t u
  · right
    refine ⟨?_,e⟩
    simp only [Flag.stain_id,Hom.leak_shadow]
    simp only [Sub.leak_eq,← Hom.image_sup]
    split
    · rtrop only [gG,
        ((x.split (u+t)).sup (y.split u)).dim_slice_add on al lr,
        ((y.split (u+t)).sup (x.split u)).dim_slice_add on al lr,
        (x.split u).dim_slice_add on al lr, (y.split u).dim_slice_add on al lr]
    · trop only
  · left
    have m : g.v ≼ₐ[(G.res g.v).val] 1 := by rtrop only [gG]
    simp only [
      (Hom.fits_shadow _ x.fits).stain_eq_zero (Hom.fits_shadow _ y.fits) e m,
      (Hom.fits_shadow _ y.fits).stain_eq_zero (Hom.fits_shadow _ x.fits) e m,
      add_zero,sub_self]
