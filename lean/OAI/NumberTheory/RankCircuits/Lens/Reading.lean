/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.Quote
public import OAI.NumberTheory.RankCircuits.Lens.LensDim

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096

variable {z : Station} {g : Scale} {n : HitSide} {L H : Slot} {S : HFinset hPrimes}
variable {p : HPrime}

namespace HitSide.Eligible

theorem low_error (e : n.Eligible L H p) :
    (n.low L H p).ell + (n.low L H p).t / (n.high L H p).t ≼ n.error L H := by
  trop [e.low_ell,n.low_sub L H p,n.high_sub L H p]

theorem high_error (e : n.Eligible L H p) :
    (n.high L H p).ell +
      (n.high L H p).t / ((p.num ^ (1 : ℕˢ)) * (n.low L H p).t)
    ≼ n.error L H := by
  rw [show p.num ^ (1 : ℕˢ) = p.num by standardize; exact pow_one _]
  trop [e.high_ell,n.low_sub L H p,n.high_sub L H p,e.num]

end HitSide.Eligible

namespace Station
open Params Chassis Sheets Plates Trial Factory
variable {κC : HX.Sig z.G} {C : HX z.G κC} {X : C.Obj} {P : RadialView X} {U : X.Sub} {f : HPrime → z.G.R}

namespace LowRead
variable (a : z.LowRead g n L H S P U f)
include a

theorem on : P.On L.a L.b := (Classical.choose_spec a.sized).toOn

theorem locked (p : HPrime) : P.Locked g (n.low L H p) U := by
  cases n
  · exact a.on.locked_full g U
  · exact (a.split rfl).locked _


theorem hit (hp : p ∈ S) :
    (f p).val - n.dim L H p * P.hlShare (n.low L H p) L U
    ≼ n.dim L H p * n.error L H := by
  have e := a.cross.hit hp
  obtain ⟨_,sz⟩ := a.sized
  have h := (a.prices hp).hit (a.cross.pairing hp) a.cross.low (n.low_sub ..)
    sz a.gd (a.reads.hit e) (a.locked p)
  rw [← HitSide.dim] at h
  trop only [h,e.low_error]

theorem len_hit (hp : p ∈ S) :
    (f p).val - n.dim L H p * P.lenShare (n.low L H p) U
    ≼ n.dim L H p * n.error L H := by
  have e := a.cross.hit hp
  obtain ⟨_,sz⟩ := a.sized
  have h := (a.prices hp).len_hit (a.cross.pairing hp) a.cross.low (n.low_sub ..)
    sz (a.reads.hit e) (a.locked p)
  rw [← HitSide.dim] at h
  trop only [h,e.low_error]

private theorem term (p : HPrime) (hp : p ∈ S) :
    (f p).val - n.term L H (fun x => (P.hlUp L U x).val) (H.muOn H.a) p
    ≼ n.dim L H p * n.error L H := by
  rw [n.term_low]; exact a.hit hp

theorem mass : L.AsMass z.G (fun x => (P.hlUp L U x).val) L.nu (n.error L H) := by
  obtain ⟨_,sz⟩ := a.sized
  exact sz.hl_mass (by trop [a.cross.goodSlots]) a.cross.low.warm.inRange U (n.error_pos L H)
    (by trop [a.cross.err_regular])

variable [z.G.Light S]

theorem total :
    (Scale.sumOn S f).val - (P.hl L U).val * H.mu
    ≼ hitVolume L H * n.error L H := by
  have h := a.cross.sum_total a.mass
    ((H.stencil_mu (n.error_pos L H).le).asMass z.G) f a.term a.legal
  rwa [H.muOn_sub,H.muOn_full,← Scale.R.val_sub,a.on.hlUp_full] at h

theorem inside {l r} (c : (n.wide L H).Cell l r) :
    (Scale.sumOn (n.inside L H S l r) f).val -
      ((P.hlUp L U (n.pick L.b r)).val - (P.hlUp L U (n.pick L.a l)).val) *
        H.muOn (n.pick l H.a) (n.pick r H.b)
    ≼ hitVolume L H * n.error L H := by
  have h := a.cross.sum_inside a.mass
    ((H.stencil_mu (n.error_pos L H).le).asMass z.G) f a.term c a.legal
  rwa [H.muOn_sub] at h

end LowRead

namespace HighRead
variable (a : z.HighRead g n L H S P U f)
include a

theorem on : P.On H.a H.b := (Classical.choose_spec a.sized).toOn

theorem locked (p : HPrime) : P.Locked g (n.high L H p) U := by
  cases n
  · exact (a.split rfl).locked _
  · exact a.on.locked_full g U

theorem hit (hp : p ∈ S) :
    (f p).val - n.dim L H p * P.lenShare (n.high L H p) U
    ≼ n.dim L H p * n.error L H := by
  have e := a.cross.hit hp
  obtain ⟨_,sz⟩ := a.sized
  have h := (a.prices hp).hit (a.cross.pairing hp) a.cross.high (n.high_sub ..)
    sz (a.reads.hit e) (a.locked p)
  rw [← HitSide.dim] at h
  trop only [h,e.high_error]

private theorem term (p : HPrime) (hp : p ∈ S) :
    (f p).val - n.term L H (L.nuOn L.a) (fun x => (P.lenUp U x).val) p
    ≼ n.dim L H p * n.error L H := by
  rw [n.term_high]; exact a.hit hp

theorem mass : H.AsMass z.G (fun x => (P.lenUp U x).val) H.mu (n.error L H) := by
  obtain ⟨_,sz⟩ := a.sized
  exact sz.len_mass (by trop [a.cross.goodSlots]) U (n.error_pos L H)
    (by trop [a.cross.err_regular])

variable [z.G.Light S]

theorem total :
    (Scale.sumOn S f).val - L.nu * U.dim.val
    ≼ hitVolume L H * n.error L H := by
  have h := a.cross.sum_total ((L.stencil_nu (n.error_pos L H).le).asMass z.G)
    a.mass f a.term a.legal
  rwa [L.nuOn_sub,L.nuOn_full,← Scale.R.val_sub,a.on.lenUp_full] at h

theorem inside {l r} (c : (n.wide L H).Cell l r) :
    (Scale.sumOn (n.inside L H S l r) f).val -
      L.nuOn (n.pick L.a l) (n.pick L.b r) *
        ((P.lenUp U (n.pick r H.b)).val - (P.lenUp U (n.pick l H.a)).val)
    ≼ hitVolume L H * n.error L H := by
  have h := a.cross.sum_inside ((L.stencil_nu (n.error_pos L H).le).asMass z.G)
    a.mass f a.term c a.legal
  rwa [L.nuOn_sub] at h

end HighRead
end Station
end OAI.NumberTheory.RankCircuits.Square
