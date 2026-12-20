/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Bridge

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo

open Arena HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X Y Z : C.Obj}

variable (f : X ⟶ₕ Y) (g : Y ⟶ₕ Z) (U V : X.Sub)

/-- Part of leakage in the kernel. -/
def refund := (U ⊓ f.ker).leak V

lemma refund_both : refund f U V = (U ⊓ f.ker).leak (V ⊓ f.ker) := by
  rw [refund,Sub.leak,Sub.leak]
  have e : U ⊓ f.ker ⊓ (V ⊓ f.ker) = U ⊓ f.ker ⊓ V := by
    rw [inf_comm V, ← inf_assoc, inf_assoc U f.ker f.ker, inf_idem]
  rw [e]

lemma refund_left :
    U.leak V - refund f U V = (f.image U).dim - (f.image (U ⊓ V)).dim := by
  have e : U ⊓ f.ker ⊓ V = U ⊓ V ⊓ f.ker := by ac_rfl
  rw [Sub.leak, refund, Sub.leak,e]
  linear_combination f.dim_inf_ker_add_image (U ⊓ V) - f.dim_inf_ker_add_image U

lemma map_inf_le : f.image (U ⊓ V) ≤ f.image U ⊓ f.image V :=
  le_inf (f.image_mono inf_le_left) (f.image_mono inf_le_right)

lemma refund_le :
    (f.image U).leak (f.image V) + refund f U V ≤ U.leak V := by
  rw [← le_sub_iff_add_le, refund_left, Sub.leak]
  exact sub_le_sub_left (Sub.dim_mono (map_inf_le ..)) _

lemma refund_comp_le :
    (f.image U).leak (f.image V) - refund g (f.image U) (f.image V) ≤
      U.leak V - refund (g.comp f) U V := by
  rw [refund_left,refund_left,Hom.image_comp,Hom.image_comp]
  exact sub_le_sub_left (Sub.dim_mono (g.image_mono (map_inf_le ..))) _

lemma refund_le_comp :
    refund f U V + refund g (f.image U) (f.image V) ≤ refund (g.comp f) U V := by
  have d := Sub.dim_mono (inf_le_inf_left g.ker (map_inf_le f U V))
  rw [inf_comm g.ker,inf_comm g.ker] at d
  have a := refund_left f U V
  have b := refund_left g (f.image U) (f.image V)
  rw [Sub.leak] at b
  have c := refund_left (g.comp f) U V
  rw [Hom.image_comp,Hom.image_comp] at c
  linear_combination d - a - b + c +
    g.dim_inf_ker_add_image (f.image U ⊓ f.image V) -
    g.dim_inf_ker_add_image (f.image (U ⊓ V))

lemma refund_mono {f : X ⟶ₕ Y} {k : X ⟶ₕ Z} (le : f.ker ≤ k.ker) :
    refund f U V ≤ refund k U V :=
  Sub.leak_mono_left (inf_le_inf_left U le) _

variable {P : Board G}

namespace Body
variable (a : Body P X)

/-- A run-cut. -/
def sub (k t) := (a.run k).cut t

def leak (i j : P.K) (t u : ℝˢ) := (a.sub i t).leak (a.sub j u)

def refund (a : Body P X) (f : X ⟶ₕ Y) (i j : P.K) (t u : ℝˢ) :=
  Por.refund f (a.sub i t) (a.sub j u)

lemma refund_mono {f : X ⟶ₕ Y} {k : X ⟶ₕ Z} (le : f.ker ≤ k.ker) (i j t u) :
    a.refund f i j t u ≤ a.refund k i j t u := Por.refund_mono _ _ le

lemma fluidity : P.Fluid a.leak a.energy := a.fluid

end Body

namespace Bridge

variable {a : Body P X} {b : Body P Y} {f} (h : Bridge a b f)
include h

lemma after (i j t u) :
    (f.image (a.sub i t)).leak (f.image (a.sub j u)) =ₐ[P.prec] b.leak i j t u :=
  P.leak_eq (h.cut ..) (h.cut ..)

lemma refunded (g : Y ⟶ₕ Z) (i j t u) :
    refund g (f.image (a.sub i t)) (f.image (a.sub j u)) =ₐ[P.prec] b.refund g i j t u :=
  P.leak_eq (ee_inf (h.cut ..) (.refl _)) (h.cut ..)

lemma refund (i j t u) :
    b.leak i j t u + a.refund f i j t u ≤ₐ[P.prec] a.leak i j t u := by
  have s : _ + a.refund f i j t u ≤ a.leak i j t u :=
    refund_le f (a.sub i t) (a.sub j u)
  trop [h.after i j t u]

lemma refund_upper (g : Y ⟶ₕ Z) (i j t u) :
    b.leak i j t u - b.refund g i j t u ≤ₐ[P.prec] a.leak i j t u - a.refund (g.comp f) i j t u := by
  have s : _ - _ ≤ a.leak i j t u - a.refund (g.comp f) i j t u :=
    refund_comp_le f g (a.sub i t) (a.sub j u)
  trop [h.after i j t u, h.refunded g i j t u]

lemma refund_lower (g : Y ⟶ₕ Z) (i j t u) :
    a.refund f i j t u + b.refund g i j t u ≤ₐ[P.prec] a.refund (g.comp f) i j t u := by
  have s : a.refund f i j t u + _ ≤ a.refund (g.comp f) i j t u :=
    refund_le_comp f g (a.sub i t) (a.sub j u)
  trop [h.refunded g i j t u]
