/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.Eye
public import OAI.NumberTheory.RankCircuits.HX.BarAPI

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096

variable {g G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} [H.Rolls]
variable {X : C.Obj} {Y : H.Obj} {B : G.R} {R : X.Sub → Y.Sub}

/-- A monotone reduction of subspaces to free bars. -/
structure BarModel (B : G.R) (R : X.Sub → Y.Sub) : Prop where
  mono : Monotone R
  top : R ⊤ = ⊤
  free (U : X.Sub) : (R U).Free B U.dim

namespace BarModel
open HX.Obj
variable {t : G.R} {Q : Y.Sub}

theorem bot (h : BarModel B R) : R ⊥ = ⊥ := by
  rw [← Sub.dim_eq_zero,(h.free ⊥).dim]; simp

theorem ambient (h : BarModel B R) : Y.Free B X.dim := by
  simpa [h.top] using h.free ⊤

theorem nonneg (h : BarModel B R) : 0 ≤ B := h.ambient.nonneg

theorem leak (h : BarModel B R) (U : X.Sub) (t : G.R) :
    (R U).leak (Y.rollIm t) = min (max t 0) B * U.dim :=
  (h.free U).leak_rollIm h.ambient t

theorem roll (h : BarModel B R) (U : X.Sub) (t : G.R) :
    R U ⊓ Y.rollIm t = (R U).roll t :=
  (h.free U).inf_rollIm h.ambient t

theorem leak_le (h : BarModel B R) (q : Y.rollIm t ≤ Q) (t0 : 0 ≤ t) (U : X.Sub) :
    (R U).leak Q ≤ t * U.dim := by
  apply le_trans (Sub.leak_anti_right _ q)
  rw [h.leak,max_eq_left t0]
  exact mul_le_mul_of_nonneg_right (min_le_left ..) U.dim_nonneg

theorem le_leak (h : BarModel B R) (q : Q ≤ Y.rollIm t) (tb : t ≤ B) (U : X.Sub) :
    t * U.dim ≤ (R U).leak Q := by
  apply le_trans _ (Sub.leak_anti_right _ q)
  rw [h.leak]
  exact mul_le_mul_of_nonneg_right (le_min (le_max_left ..) tb) U.dim_nonneg

theorem leak_sup (h : BarModel B R) (q : Y.rollIm t ≤ Q) (t0 : 0 ≤ t) (U V : X.Sub) :
    (R U).leak (R V ⊔ Q) ≤ t * U.leak V := by
  apply le_trans (Sub.leak_anti_right _ (sup_le_sup (h.mono (inf_le_right (a:=U))) q))
  have e := Sub.sup_leak (R U) (R (U ⊓ V)) (Y.rollIm t)
  rw [sup_eq_left.mpr (h.mono inf_le_left),h.leak,h.leak,max_eq_left t0] at e
  cash [U.leak_nonneg V] unfold [Sub.leak]

theorem leak_sub (h : BarModel B R) (q : Y.rollIm t ≤ Q) (t0 : 0 ≤ t) (U V : X.Sub) :
    (R U).leak Q - (R V).leak Q ≤ t * U.leak V := by
  rw [sub_le_iff_le_add]
  apply le_trans (Sub.leak_mono_left (le_sup_left (b := R V)) _)
  rw [Sub.sup_leak]; exact add_le_add_left (h.leak_sup q t0 U V) _

variable {Z : H.Obj} {f : Y ⟶ₕ Z}

/-- Through a short projection, reduction is Lipschitz. -/
theorem leak_image (h : BarModel B R) (q : Y.rollIm t ≤ f.ker) (t0 : 0 ≤ t) (U V : X.Sub) :
    (f.image (R U)).leak (f.image (R V)) ≤ t * U.leak V := by
  rw [Hom.leak_image,Hom.preimage_image,sup_comm]
  exact h.leak_sup q t0 U V

theorem image_mono (h : BarModel B R) (q : Y.rollIm t ≤ f.ker)
    (tm : g.Mod t.val) {U V : X.Sub} (e : U ⊆ₐ[g] V) :
    f.image (R U) ⊆ₐ[g] f.image (R V) := by
  rw [Sub.leAt_eye]
  have q' : Y.rollIm (max t 0) ≤ f.ker := (Y.rollIm_anti (le_max_left ..)).trans q
  rtrop [h.leak_image q' (le_max_right ..) U V,e.tiny,(f.image (R U)).leak_nonneg (f.image (R V))]

theorem image_congr (h : BarModel B R) (q : Y.rollIm t ≤ f.ker)
    (tm : g.Mod t.val) {U V : X.Sub} (e : U ≡ₐ[g] V) :
    f.image (R U) ≡ₐ[g] f.image (R V) :=
  ⟨h.image_mono q tm e.1,h.image_mono q tm e.2⟩

end BarModel
end OAI.NumberTheory.RankCircuits.Square
