/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Equal
public import OAI.NumberTheory.RankCircuits.HX.BarSaturation

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo


open HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} [C.Rolls] {X Y : C.Obj}
variable {R U : X.Sub} {V : Y.Sub} {f : X ⟶ₕ Y}
variable {B m k d t n : G.R}

private lemma suffix_count
    (x : X.Free B k) (r : R.Free B m) (y : Y.Free d n)
    (t₀ : 0 ≤ t) (t₁ : t ≤ B) (t₂ : t ≤ d)
    (range : Y.rollIm (d-t) ≤ f.image R) :
    (R ⊓ f.ker).leak (X.rollIm t) = t*m - t*n := by
  have total : R.dim - (R.roll t).dim = t*m := by
    rw [r.dim,r.dim_roll,max_eq_left t₀,max_eq_left (sub_nonneg.mpr t₁)]
    ring
  have s := f.dim_inf_ker_add_image (R.roll t)
  rw [← y.ker] at range
  rw [f.image_roll, Sub.dim_roll,
    inf_of_le_right range, ← depth_ker, y.depth, max_eq_left t₀,
    min_eq_left t₂] at s
  rw [Sub.leak,show R ⊓ f.ker ⊓ X.rollIm t = R.roll t ⊓ f.ker by rw [← r.inf_rollIm x]; ac_rfl]
  linarith [f.dim_inf_ker_add_image R]


/-- Relative prefix saturation on a packed free subobject of X.
Its total width m matches the target width; V is prescribed
target subspace, U supplied source. If the map is almost-surj
in the suffix sense, U fills the visible preimage. -/
lemma surcharge (P : Board G)
    (x : X.Free B k) (r : R.Free B m)
    (y : Y.Free d m) (v : V.Free d n)
    (t₀ : 0 ≤ t) (t₁ : t ≤ B) (t₂ : t ≤ d)
    (range : Y.rollIm (d-t) ≤ f.image R)
    (u : U ⊆ₐ[P.g] R)
    (push : U ⊆ₐ[P.g] f.preimage V)
    (mass : t*n ≤ₐ[P.prec] U.leak (X.rollIm t)) :
    R ⊓ f.preimage V ⊆ₐ[P.g] U ⊔ X.rollIm t := by
  have eq : (R ⊓ f.preimage V).leak (X.rollIm t) = t*n := by
    have e : (V.proj.comp f).ker = f.preimage V := by
      rw [← Hom.preimage_bot, Hom.preimage_comp,Hom.preimage_bot,V.proj_ker]
    rw [← e,suffix_count x r (v.quo y) t₀ t₁ t₂]
    · ring
    · rw [Hom.image_comp,← Hom.proj_rollIm]
      exact V.proj.image_mono range
  refine (LeAt.of_le le_sup_left).trans
    (P.equal (eye_sup (eye_into u push) (.refl _)) ?_).2
  rw [← eq,Sub.leak_eq,Sub.leak_eq] at mass
  trop
