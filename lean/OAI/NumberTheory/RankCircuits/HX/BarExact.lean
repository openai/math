/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.BarDepth

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} [C.Rolls]
variable {X Y : C.Obj} {U V : X.Sub} {B m n k : G.R}

namespace Obj.Sub

/-- Depth after mapping a subspace: colength of the kernel plus suffix,
inside the original subspace. -/
theorem depth_image (f : X ⟶ₕ Y) (U : X.Sub) (t : G.R) :
    (f.image U).depth t = U.leak (f.ker ⊔ U.roll t) := by
  rw [← Hom.preimage_image, ← Hom.leak_image,Hom.image_roll,leak,
    inf_eq_right.mpr (roll_le_self ..)]
  rfl

theorem dim_roll_image (f : X ⟶ₕ Y) (U : X.Sub) (t : G.R) :
    ((f.image U).roll t).dim = (U.roll t).leak f.ker := by
  rw [← Hom.image_roll,← leak_bot,Hom.leak_image,Hom.preimage_bot]

/-- Intersection of a free subbar with an ambient suffix —
version with two nested subbars of potentially larger (nonfree) object. -/
theorem Free.inf_roll (u : U.Free B m) (v : V.Free B k) (h : U ≤ V) (t : G.R) :
    U ⊓ V.roll t = U.roll t := by
  have e := u.inf_ker (B-t)
  have e' := v.inf_ker (B-t)
  rw [sub_sub_cancel] at e e'
  rw [← e', ← inf_assoc, inf_eq_left.mpr h,e]

/-- Free kernel and free image gives free extension, assuming still killed at B. -/
theorem free_of_ker_image (f : X ⟶ₕ Y) (u : (U ⊓ f.ker).Free B m)
    (v : (f.image U).Free B k) (e : U.roll B = ⊥) :
    U.Free B (m+k) := by
  apply free_of_lower u.nonneg _ e
  · intro t ht tb
    have h := dim_mono (show (U ⊓ f.ker).roll t ≤ U.roll t ⊓ f.ker from
      le_inf (roll_mono _ inf_le_left) ((roll_le_self ..).trans inf_le_right))
    rw [u.dim_roll] at h
    have d := v.dim_roll t
    rw [dim_roll_image,leak] at d
    cash
  · rw [mul_add, ← u.dim, ← v.dim, f.dim_inf_ker_add_image]

/-- Free middle and free kernel gives free image. -/
theorem Free.image (u : U.Free B m) (f : X ⟶ₕ Y) (v : (U ⊓ f.ker).Free B k) :
    (f.image U).Free B (m-k) where
  nonneg := u.nonneg
  dim_roll t := by
    have e : (U ⊓ f.ker).roll t = U.roll t ⊓ f.ker := by
      rw [← v.inf_roll u inf_le_left,inf_comm U,inf_assoc,
        inf_eq_right.mpr (roll_le_self ..),inf_comm]
    rw [dim_roll_image,leak,← e, v.dim_roll,u.dim_roll]
    ring

/-- Free middle and free image implies suffix saturation in kernel. -/
theorem Free.roll_inf_ker (u : U.Free B m) (f : X ⟶ₕ Y)
    (w : (f.image U).Free B k) (t : G.R) :
    U.roll t ⊓ f.ker = (U ⊓ f.ker).roll t := by
  apply le_antisymm _ (le_inf (roll_mono _ inf_le_left) ((roll_le_self ..).trans inf_le_right))
  intro s x hx'
  obtain ⟨rx,kx⟩ := mem_inf.mp hx'
  obtain ⟨x,hx,rfl⟩ := mem_roll.mp rx
  have e : f x ∈ₕ f.image (U ⊓ X.rollKer t) := by
    rw [u.inf_ker,f.image_roll, ← w.inf_ker,mem_inf]
    exact ⟨f.mem_image_of_mem hx, by rwa [mem_rollKer, ← Hom.apply_roll, ← Hom.mem_ker]⟩
  obtain ⟨y,hy,g⟩ := Hom.mem_image.mp e
  obtain ⟨hy,hk⟩ := mem_inf.mp hy
  exact mem_roll.mpr ⟨x-y, mem_inf.mpr ⟨U.sub_mem hx hy,by simp [g]⟩,
    by simp [mem_rollKer.mp hk]⟩

/-- Free middle and free image gives free kernel. -/
theorem Free.kernel (u : U.Free B m) (f : X ⟶ₕ Y) (w : (f.image U).Free B k) :
    (U ⊓ f.ker).Free B (m-k) where
  nonneg := u.nonneg
  dim_roll t := by
    have e := dim_roll_image f U t
    rw [w.dim_roll,leak,u.dim_roll,u.roll_inf_ker _ w] at e
    cash

theorem free_image_iff {f : X ⟶ₕ Y} (h : f.Injective) :
    (f.image U).Free B m ↔ U.Free B m := by
  have eq (t : G.R) : ((f.image U).roll t).dim = (U.roll t).dim := by
    rw [← f.image_roll,h.dim_image]
  constructor <;> intro e <;> refine ⟨e.nonneg,fun t => ?_⟩
  · rw [← eq,e.dim_roll]
  · rw [eq,e.dim_roll]

theorem free_obj : U.obj.Free B m ↔ U.Free B m := by
  rw [Obj.Free, ← free_image_iff U.inc_injective, Hom.image_top,inc_range]

theorem depth_obj (U : X.Sub) (t : G.R) : U.obj.depth t = U.depth t := by
  rw [Obj.depth, ← U.inc_injective.dim_image, Hom.image_rollIm,inc_range,dim_obj]; rfl

theorem depth_quo (U : X.Sub) (t : G.R) :
    U.quo.depth t = (⊤ : X.Sub).leak (U ⊔ X.rollIm t) := by
  have := depth_image U.proj ⊤ t
  rwa [Hom.image_top,U.proj_surjective.range,proj_ker] at this

theorem Free.quo (u : U.Free B m) (h : X.Free B k) : U.quo.Free B (k-m) := by
  have := h.image U.proj (k:=m) (by simpa)
  rwa [Hom.image_top,U.proj_surjective.range] at this

theorem Free.mass_eq (u : U.Free B m) (h : U.dim = B * k) : U.Free B k := by
  apply free_of_interval u.nonneg
  intro t t0 tb
  rw [u.dim_roll]
  cash [u.dim]

theorem Free.div (u : U.Free B m) : U.Free B (U.dim/B) :=
  u.mass_eq (by cash [u.dim])

/-- Direct summands of a free bar. -/
theorem free_of_summand (w : (U ⊔ V).Free B k) (disj : U ⊓ V = ⊥) (dim : U.dim = B*m) :
    U.Free B m := by
  have z : ((U ⊔ V).roll B) = ⊥ := w.kill
  rw [roll_sup,sup_eq_bot_iff] at z
  apply free_of_lower w.nonneg dim z.1
  intro t t0 tb
  have d : V.dim = B*(k-m) := by
    have := dim_inf_add_sup U V
    rw [disj, dim_bot, w.dim] at this
    cash
  have h := w.dim_roll t
  rw [roll_sup] at h
  cash [roll_chord z.2 d t0 tb, dim_inf_add_sup (U.roll t) (V.roll t),
    dim_nonneg (U.roll t ⊓ V.roll t)]

/-- Prefix quotient or any realization. -/
theorem Free.image_prefix (u : U.Free B m) {t : G.R} (t0 : 0 ≤ t) (tb : t ≤ B)
    (f : X ⟶ₕ Y) (e : U ⊓ f.ker = U.roll t) :
    (f.image U).Free t m := by
  apply free_of_interval t0
  intro r r0 rt
  have eq : U.roll r ⊓ f.ker = U.roll t :=
    le_antisymm ((inf_le_inf_right _ (roll_le_self ..)).trans (le_of_eq e))
      (le_inf (roll_anti U rt) (by rw [← e]; exact inf_le_right))
  rw [dim_roll_image,leak,eq,u.dim_roll,u.dim_roll]
  rw [max_eq_left t0,max_eq_left r0,max_eq_left (sub_nonneg.mpr tb),
    max_eq_left (sub_nonneg.mpr (rt.trans tb))]
  ring

theorem Free.proj_prefix (u : U.Free B m) (h : X.Free B k)
    {t : G.R} (t0 : 0 ≤ t) (tb : t ≤ B) :
    ((X.rollIm t).proj.image U).Free t m :=
  u.image_prefix t0 tb _ (by rw [proj_ker,u.inf_rollIm h])

end Obj.Sub

theorem Obj.Free.quo_prefix (h : X.Free B m) {t : G.R} (t0 : 0 ≤ t) (tb : t ≤ B) :
    (X.rollIm t).quo.Free t m := by
  have := h.proj_prefix h t0 tb
  rwa [Hom.image_top,(X.rollIm t).proj_surjective.range] at this

end OAI.NumberTheory.RankCircuits.HX
