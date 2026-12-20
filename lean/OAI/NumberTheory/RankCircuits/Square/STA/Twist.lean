/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.STA.Restrict

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj Yard Curve Curve.Bundle

set_option synthInstance.maxSize 4096

open scoped CastFees
namespace Station
open Params Chassis Sheets Plates Trial Factory

variable (z : Station)
  {s t : Slot} {x y : ℝˢ} {p : HPrime} {M N : Swatch}

variable {e : ℤˢ}

private theorem twist_nonneg (hs : s.Mod z.u) (hp : z.Has p)
    (hx : z.u.Mod x) (hm : z.Worn M) (he : z.u.Mod (z.load e)) (h0 : 0 ≤ e) :
    (z.slot s x M).Budget z.u (z.slot s (x + z.fare p e) (M.twist p e))
      (z.ver s (z.powMat p e)) 0 := by
  obtain ⟨i,rfl⟩ : ∃ i : ℕˢ, e = i := by standardize with h0; exact ⟨e.toNat,(Int.toNat_of_nonneg h0).symm⟩
  have h := z.ok_powMat p i
  refine z.slot_ver hs hx (by trop) hm (hm.twist p (by trop)) h (by trop) ?_
  intro q _
  rw [Swatch.twist_at]
  split
  · subst q
    exact z.flies_twist ..
  · exact h.flies ..

theorem turn_inverse (hs : z.Live s) (he : z.d.Mod (z.fare p e)) :
    let f := z.ver s (z.powMat p e)
    let g := z.ver s (z.powMat p (-e))
    f.comp g = Hom.id _ ∧ g.comp f = Hom.id _ := by
  dsimp only
  have a : z.Cheap (z.powMat p e) := by trop
  have b : z.Cheap (z.powMat p (-e)) := by trop [z.fare_neg_exp p e]
  rw [← z.ver_mul hs a b,← z.ver_mul hs b a,← z.powMat_add,← z.powMat_add,
     add_neg_cancel,neg_add_cancel,z.powMat_zero,z.ver_one hs]
  exact ⟨rfl,rfl⟩

theorem twist_vol (hs : s.Mod z.u) (hp : z.Has p)
    (hx : z.u.Mod x) (hm : z.Worn M) (he : z.u.Mod (z.load e)) :
    (z.slot s x M).vol =ₐ[z.u.v] (z.slot s (x + z.fare p e) (M.twist p e)).vol := by
  have ls : z.Live s := by trop
  have de : z.d.Mod (z.load e) := by trop
  have h := z.slot_vol ls (show z.u.Mod (x + z.fare p e) by trop) (hm.twist p de)
  rw [add_mul,z.index_twist ls hm hp de] at h
  have mf : z.G.Mod (z.fare p e * s.nu) := by trop
  rtrop only [h,mf,z.gaps,z.slot_vol ls hx hm]

private theorem twist_exact (hs : s.Mod z.u) (hp : z.Has p)
    (hx : z.u.Mod x) (hm : z.Worn M) (he : z.u.Mod (z.load e)) :
    (z.slot s x M).Budget z.u (z.slot s (x + z.fare p e) (M.twist p e))
      (z.ver s (z.powMat p e)) 0 := by
  rcases le_total 0 e with h|h
  · exact z.twist_nonneg hs hp hx hm he h
  have hy : z.u.Mod (x + z.fare p e) := by trop
  have k := z.twist_nonneg (e := -e) hs hp hy
    (hm.twist p (e := e) (by trop)) (by trop) (neg_nonneg.mpr h)
  rw [z.fare_neg_exp,add_neg_cancel_right,← Swatch.twist_add,add_neg_cancel,Swatch.twist_zero] at k
  have inv := z.turn_inverse (s := s) (e := e) (p := p) (by trop) (by trop)
  exact (k.inverse _ inv.2 inv.1).relax (by trop -triggers only [z.twist_vol hs hp hx hm he])

theorem slot_twist (hs : s.Mod z.u) (hp : z.Has p)
    (hx : z.u.Mod x) (hy : z.u.Mod y) (hm : z.Worn M)
    (h : x + z.fare p e =ₐ[z.u.v] y) :
    (z.slot s x M).Budget z.u (z.slot s y (M.twist p e))
      (z.ver s (z.powMat p e)) 0 := by
  simpa only [Hom.id_comp,zero_add] using
    (z.slot_width hs (x := x+z.fare p e) (by trop) hy
      (hm.twist p (e := e) (by trop)) (by trop)).comp
      (z.twist_exact hs hp hx hm (by trop))

theorem slot_twist_back (hs : s.Mod z.u) (hp : z.Has p)
    (hx : z.u.Mod x) (hy : z.u.Mod y) (hm : z.Worn M)
    (h : x + z.fare p e =ₐ[z.u.v] y) :
    (z.slot s y (M.twist p e)).Budget z.u (z.slot s x M)
      (z.ver s (z.powMat p (-e))) 0 := by
  have k := z.slot_twist (e := -e) hs hp hy hx
    (hm.twist p (e := e) (by trop)) (by rw [z.fare_neg_exp]; trop)
  rwa [← Swatch.twist_add,add_neg_cancel,Swatch.twist_zero] at k

end Station
end OAI.NumberTheory.RankCircuits.Square
