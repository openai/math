/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.Reading

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


namespace RadialView
variable {g G : Scale} {κC : HX.Sig G} {C : HX G κC} {X : C.Obj}
variable {P : RadialView X} {s t : Slot} {U : X.Sub}

theorem On.lenShare_full (p : P.On s.a s.b) (U : X.Sub) :
    P.lenShare s U = U.dim.val / s.mu := by
  rw [lenShare,← Scale.R.val_sub,p.lenUp_full]

theorem On.hlShare_full (p : P.On s.a s.b) (U : X.Sub) :
    P.hlShare s s U = (P.hl s U).val / s.nu := by
  rw [hlShare,← Scale.R.val_sub,p.hlUp_full]

/-- With radial stability on a hit, its ordinary-length share can be
computed using the projection there. -/
theorem Locked.lenShare (h : P.Locked g t U) (p : P.On s.a s.b)
    (m : g.Mod t.mu⁻¹) :
    P.lenShare t U =ₐ[g.v] (P.spread t U).dim.val / t.mu := by
  have l : (P.hard t U).dim ≤ _ := Obj.Sub.dim_mono (p.le_gain U t.lt.le)
  have r : _ ≤ (P.spread t U).dim := Obj.Sub.dim_mono (P.gain_le U t.a t.b)
  have e : (P.gain U t.a t.b).dim.val =ₐ[g.v] (P.spread t U).dim.val := by
    rtrop only [l,r,h.close p]
  rw [RadialView.lenShare,← Scale.R.val_sub,p.len_increment U t.lt.le,div_eq_mul_inv,div_eq_mul_inv]
  exact e.mul_right m

namespace Sized
variable {k : G.R}

/-- For narrow slots, even without stability the horizontal share agrees
with the ordinary-length share up to a small width error. -/
theorem hl_length (p : P.Sized s k) (hs : s.Good g) (lt : g < G) (U : X.Sub) :
    (P.hl s U).val - s.nu * (U.dim.val / s.mu) ≼ s.nu * s.ell := by
  have r := Slot.RadSub.refl s
  have w : s.Warm g G := ⟨hs.1,lt⟩
  have t := p.tight (by trop) r (by trop) (by trop) (p.locked_full g U)
  have e := t.compare (p.hl_bracket w le_rfl r U) (p.len_bracket s U g)
  rwa [p.hlShare_full,p.lenShare_full,mul_div_cancel₀ _ s.nu_pos.ne',add_zero] at e

theorem length_sized (p : P.Sized s k) (hs : s.Mod G) (U : X.Sub) : U.dim.val ≼ s.mu := by
  have u : U ≤ (P.slice s.a s.b).range := by
    rw [p.slice_all]; intro a x _
    exact Hom.mem_range.mpr ⟨x,by simp⟩
  simpa [s.muOn_full] using p.dim_density hs s.full u

end Sized
end RadialView

namespace Station
open Params Chassis Sheets Plates Trial Factory
variable {z : Station} {g : Scale} {n : HitSide} {L H : Slot} {S : HFinset hPrimes}
variable {κC : HX.Sig z.G} {C : HX z.G κC} {X : C.Obj} {P : RadialView X} {U : X.Sub} {f : HPrime → z.G.R}

namespace LowRead
variable [z.G.Light S] (a : z.LowRead g n L H S P U f)
include a

theorem total_length :
    (Scale.sumOn S f).val - hitVolume L H * (U.dim.val / L.mu)
    ≼ hitVolume L H * (L.ell + n.error L H) := by
  obtain ⟨_,sz⟩ := a.sized
  have e := sz.hl_length a.cross.goodSlots.1 (by trop) U
  have h := a.total
  trop +ring only [e,h, ((P.hl L U).val - L.nu * (U.dim.val / L.mu)) * H.mu]

theorem total_length_narrow (hn : n = .lo) :
    (Scale.sumOn S f).val - hitVolume L H * (U.dim.val / L.mu)
    ≼ hitVolume L H * n.error L H := by
  have : n.nar L H = L := by rw [hn]; rfl
  have eq : (n.nar L H).ell = L.ell := by rw [this]
  trop only [a.total_length,eq]

end LowRead
end Station
end OAI.NumberTheory.RankCircuits.Square
