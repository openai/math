/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.VLShape
public import OAI.NumberTheory.RankCircuits.Rectangle.SlicePower

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096

namespace Station
open Params Chassis Sheets Plates Trial Factory

private theorem error_bound (s : Slot) (p : HPrime) (m : Mode) :
    0 ≤ s.t * p.log * m.flag ∧ s.t * p.log * m.flag ≤ s.t * p.log := by
  have e : 0 ≤ s.t * p.log := by trop
  unfold Mode.flag; split <;> simp [e]

variable (z : Station) {s : Slot} {p : HPrime} {m : Mode}

/-- Slot satisfies the vertical shape, with full window error or
no error (ratio mode). -/
theorem vlShape (hs : z.Live s) (hp : z.Has p) (hm : z.Valid m) :
    VLShape z s p (s.t * p.log * m.flag) (z.radY s p m) (z.powY s p m) where
  live := hs
  has := hp
  error := error_bound ..
  legal := by legal
  add := z.powY_add hs hp hm
  zero := z.powY_zero hs hp hm
  window {i} mi := by
    have mf : z.G.Mod (z.fare p i) := mi.mono (by trop only)
    have me : z.G.Mod (s.t * p.log * m.flag) := by
      trop only [hs,hp,error_bound s p m]
    rw [← Scale.res_sub mf me, ← Scale.res_add mf me]
    have rad := z.radY_on hs hp hm
    constructor
    · intro x
      rw [Hom.image_le_iff]; intro a ha
      obtain ⟨b,rfl⟩ := Hom.mem_range.mp ha
      rw [← Hom.comp_apply,z.radY_powY hs hp hm,Hom.comp_apply]
      exact Hom.apply_mem_range ..

    · intro x l r
      have x0 := (s.a_pos.trans_le l).ne'
      have mx : z.G.Mod x⁻¹ := by trop only [hs, l]
      rw [← rad.slice_left, ← Scale.res_mul (mf.sub me) mx]
      apply z.slice_powY_le hs hp hm ⟨le_rfl,l,r⟩ ((mf.sub me).mul mx)
      rw [mul_assoc _ x⁻¹,inv_mul_cancel₀ x0,mul_one]
      exact .refl _
    · intro x l r
      have x0 := (s.a_pos.trans_le l).ne'
      have mx : z.G.Mod x⁻¹ := by trop only [hs, l]
      rw [← rad.right, ← RadialView.slice, ← Scale.res_mul (mf.add me) mx]
      apply z.slice_le_powY hs hp hm ⟨l,r,le_rfl⟩ ((mf.add me).mul mx)
      rw [mul_assoc _ x⁻¹,inv_mul_cancel₀ x0,mul_one]
      exact .refl _

end Station
end OAI.NumberTheory.RankCircuits.Square
