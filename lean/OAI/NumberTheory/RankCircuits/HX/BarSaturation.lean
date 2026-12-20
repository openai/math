/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.BarExact

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} [C.Rolls]
variable {X Y : C.Obj} {U : X.Sub} {V : Y.Sub} {B m n k : G.R}

namespace Hom

/-- Suffix index identity for a homomorphism: an image sufficiently close
to surjective forces the kernel sufficiently close to zero when source
and target depths agree. -/
theorem suffix_index (f : X ⟶ₕ Y) (t : G.R) :
    f.ker.leak (X.rollIm t) = (Y.rollKer t).leak f.range + X.depth t - Y.depth t := by
  have r := f.dim_ker_add_range
  have s := f.dim_inf_ker_add_image (X.rollIm t)
  rw [image_rollIm,Sub.dim_roll, inf_comm f.range] at s
  rw [Y.depth_ker,depth,Sub.leak,Sub.leak, inf_comm f.ker]
  cash

variable {c : G.R} {f : X ⟶ₕ Y}

theorem ker_suffix (x : X.Free B k) (y : Y.Free B k) (h : Y.rollIm c ≤ f.range) :
    f.ker ≤ X.rollIm (B-c) := by
  rw [← Sub.leak_eq_zero,suffix_index, ← y.im, Sub.leak_eq_zero.mpr h, x.depth, y.depth]
  ring

theorem proj_rollIm (U : X.Sub) (t : G.R) :
    U.proj.image (X.rollIm t) = U.quo.rollIm t := by
  rw [image_rollIm,U.proj_surjective.range]; rfl

/-- Under a suffix bound, the full preimage of a compatible free target
subbar differs from source subbar only in final suffix. -/
theorem preimage_suffix (x : X.Free B k) (y : Y.Free B k) (u : U.Free B m) (v : V.Free B m)
    (h : Y.rollIm c ≤ f.range) (e : f.image U ≤ V) :
    f.preimage V ≤ U ⊔ X.rollIm (B-c) := by
  have hq : V.quo.rollIm c ≤ (f.quoMap U V e).range := by
    rw [← proj_rollIm]
    intro s z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    obtain ⟨t,rfl⟩ := mem_range.mp (h hw)
    exact mem_range.mpr ⟨_, quoMap_proj f U V e t⟩
  have eq : U.proj.preimage (U.quo.rollIm (B-c)) = U ⊔ X.rollIm (B-c) := by
    rw [← proj_rollIm,preimage_image,U.proj_ker]
  rw [← eq]
  intro s z hz
  rw [mem_preimage] at hz ⊢
  apply ker_suffix (u.quo x) (v.quo y) hq
  rwa [mem_ker,quoMap_proj,V.proj_eq_zero]

/-- Suffix saturation. A map of free bars of the same size and mass-density
fills an end suffix of positive length in target. If it carries one free
subbar into a second of the same size and mass-density, its image there
cannot be any larger than the carried image. -/
theorem saturation (x : X.Free B k) (y : Y.Free B k) (u : U.Free B m) (v : V.Free B m)
    (cb : c < B) (h : Y.rollIm c ≤ f.range) (e : f.image U ≤ V) :
    f.image U = V ⊓ f.range := by
  apply le_antisymm (le_inf e (image_le_range ..))
  apply Sub.le_of_full_roll (B:=B) _ (sub_pos.mpr cb)
  · intro s z hz
    obtain ⟨vz,mz⟩ := Sub.mem_inf.mp hz
    obtain ⟨a,rfl⟩ := mem_range.mp mz
    obtain ⟨b,hb,w,hw,rfl⟩ := Sub.mem_sup.mp (preimage_suffix x y u v h e (mem_preimage.mpr vz))
    rw [apply_add] at vz ⊢
    have vw : f w ∈ₕ V := by
      simpa using V.sub_mem vz (e (f.mem_image_of_mem hb))
    refine Sub.mem_sup.mpr ⟨f w,?_,_,f.mem_image_of_mem hb,add_comm ..⟩
    have g : f w ∈ₕ V.roll (B-c) := by
      rw [← v.inf_rollIm y]; exact Sub.mem_inf.mpr ⟨vw,f.apply_mem_rollIm hw⟩
    obtain ⟨t,vt,et⟩ := Sub.mem_roll.mp g
    refine Sub.mem_roll.mpr ⟨_,Sub.mem_inf.mpr ⟨vt,?_⟩,et⟩
    obtain ⟨r,rfl⟩ := mem_rollIm.mp hw
    have e' : t - f r ∈ₕ Y.rollKer (B-c) := by simp [et]
    rw [← y.im] at e'
    simpa using f.range.add_mem (h e') (f.apply_mem_range r)
  · exact le_trans (Sub.roll_le_rollIm ..) (by rw [y.kill]; exact bot_le)

theorem saturated_preimage (x : X.Free B k) (y : Y.Free B k) (u : U.Free B m) (v : V.Free B m)
    (cb : c < B) (h : Y.rollIm c ≤ f.range) (e : f.image U ≤ V) :
    f.preimage V = f.ker ⊔ U := by
  rw [← preimage_image,saturation x y u v cb h e]
  ext; simp

/-- **Tiling** the projection length through two stages of fee.
The downstream kernel f is controlled down to time c; upstream quotient
kills the final suffix of length c. -/
theorem tiling (x : X.Free B k) (y : Y.Free B k) (u : U.Free B m) (v : V.Free B m)
    (h : Y.rollIm c ≤ f.range) (e : f.image U ≤ V)
    {Q : X.Sub} (q : X.rollIm (B-c) ≤ Q) :
    V.leak (f.image Q) = V.leak f.range + U.leak Q := by
  have eq : f.preimage V ⊔ Q = U ⊔ Q :=
    le_antisymm (sup_le ((preimage_suffix x y u v h e).trans
      (sup_le_sup le_rfl q)) le_sup_right) (sup_le_sup (image_le.mp e) le_rfl)
  rw [← inf_eq_right.mpr (image_le_range f Q), Sub.leak_inf,
    inf_comm, ← image_preimage, leak_image, preimage_image,
    sup_eq_right.mpr ((ker_suffix x y h).trans q)]
  congr 1
  rw [Sub.leak_eq,eq,← Sub.leak_eq]

end Hom
end OAI.NumberTheory.RankCircuits.HX
