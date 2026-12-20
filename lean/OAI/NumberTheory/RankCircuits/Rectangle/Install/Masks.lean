/- Changed for OAI.NumberTheory.EllipticRank: install on a fair Boat. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Install.Casting
public import OAI.NumberTheory.RankCircuits.Rectangle.Mail.Spill
public import OAI.NumberTheory.RankCircuits.Rectangle.Mail.Light
public import OAI.NumberTheory.EllipticRank.Rebase.Mount

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace Boat

open HX Flow
set_option synthInstance.maxSize 4096

variable [PrismAPI] (z : Boat) [Fair z]

lemma masks : MaskPage z.press where
  emit_MM s p q x y a b c h :=
    z.spill_graph p s q a b x y c (flies_iff.mp h)

abbrev air : Air z.press where
  fly₂ := z.carry₂
  legal_fly₂ := by legal

lemma wind : AirPage z.air where
  aux_spec s p e n t m l g := by
    rw [Hom.image_le]
    exact z.aux s p e n t m l g
  fly₂_one s p := z.carry₂_one p s
  fly₂_add s p h k := z.carry₂_add p s (flies_iff.mp h) (flies_iff.mp k)
  fly₂_mul s p h k := z.carry₂_mul p s (flies_iff.mp h) (flies_iff.mp k)
  fly₂_res s p l h := z.clipHull_carry₂ p s l (flies_iff.mp h)
  fly₂_mask s p := z.carry₂_mask p s
  pour_fly s p q a b h k := z.carry_drain p s q a b (flies_iff.mp h) (flies_iff.mp k)
  fly₂_ver s p := z.carry₂_ver p s
  emit₂_MM s p x y c h := z.spill_graph₂ p s x.width y.width c (flies_iff.mp h)

lemma edges : EdgePage z.press where
  fly_edge_cleared s l p a b h k := by
    have q : z.Seat 0 := by
      rw [Params.Seat, show ((0:ℕˢ):ℤˢ) = 0 by standardize; rfl, Params.load_zero]
      trop
    apply (z.wind.pour_fly s p q a b k h).drip_le
    rw [Hom.image_le]
    intro _ x u
    rw [Hom.mem_preimage,Hom.mem_ker,← Hom.comp_apply,z.wind.fly₂_res s p l k,
      Hom.comp_apply,Hom.mem_ker.mp u, Hom.apply_zero]

end Boat
end OAI.NumberTheory.RankCircuits.Square
