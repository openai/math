/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Dye.Postmark

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth Square ScaleSeq
set_option synthInstance.maxSize 4096


namespace Sign

variable (z : Station)
variable {p : HPrime} {s : Slot} {m : Mode}

private theorem mask_flies (f : IPred (z.k.fin p)) : z.Flies s p m m (z.mask f) := by
  apply z.flies_coherent _ _ le_rfl le_rfl s
  · standardize
    intro v σ i j
    by_cases h : f v <;> simp [h,Matrix.one_apply]
    split <;> simp
  · standardize
    intro v g σ _
    by_cases h : f v <;> simp [h]

private theorem flies_one : z.Flies s p m m 1 := by
  rw [← z.vertical_one p]; exact z.ok_one.flies s p m

theorem shade_flies (f : IPred (z.k.fin p)) : z.Flies s p m m (shade z p f) :=
  z.flies_add (flies_one z)
    (z.flies_neg (z.flies_add (mask_flies z f) (mask_flies z f)))

theorem shade_image (hs : z.Live s) (hp : z.Has p) (hm : z.Valid m) (f) (U) :
    (z.fly s p m m (shade z p f)).image U ≤ U := by
  have h : z.Flies s p m m (z.mask f) := mask_flies z f
  rw [shade,z.fly_add hs hp hm hm (flies_one z) (z.flies_neg (z.flies_add h h)),
    z.fly_one hs hp hm, z.fly_neg hs hp hm hm (z.flies_add h h),
    z.fly_add hs hp hm hm h h, Hom.image_le_iff]
  intro x hx
  rw [Hom.add_apply, Hom.id_apply, Hom.neg_apply, Hom.add_apply]
  have t := (z.fly_mask_le hs hp hm U f) ((z.fly ..).mem_image_of_mem hx)
  exact U.add_mem hx (U.neg_mem (U.add_mem t t))


theorem shadow_image [PlaceAPI] (hs : z.Live s) (hp : z.Has p) (hm : z.Valid m)
    (hu : ¬ z.k.Ram p) (e : ℕˢ) {A B : z.localMat p} {C}
    (hc : z.OK C) (hb : z.OkLocal B) (f)
    (eq : A = shade z p f * z.vertical p C + z.vertical p (z.powMat p e) * B) (U) :
    (z.fly s p m m A).image U ≤
      (z.verY s p m m C).image U ⊔ (z.powY s p m e).range := by
  have a : z.Flies s p m m (shade z p f) := shade_flies z f
  have b := hc.flies s p m
  have c := z.flies_pow s p m e
  have d : z.Flies s p m m B :=
    z.flies_coherent hb (z.coherent_unram hu B) le_rfl le_rfl s
  rw [eq,z.fly_add hs hp hm hm (z.flies_mul a b) (z.flies_mul c d),
    z.fly_mul hs hp hm hm hm a b,z.fly_mul hs hp hm hm hm c d,Hom.image_le_iff]
  intro x hx
  rw [Hom.add_apply, Hom.comp_apply, Hom.comp_apply]
  apply Sub.mem_sup.mpr
  refine ⟨_, shade_image z hs hp hm f _ ((z.fly ..).mem_image_of_mem
    ((z.verY ..).mem_image_of_mem hx)), _, ?_, rfl⟩
  exact Hom.mem_range.mpr ⟨_,rfl⟩

end Sign
end OAI.NumberTheory.RankCircuits.Collision
