module
public import OAI.NumberTheory.RankCircuits.Echo.Diagnostic
public import OAI.NumberTheory.RankCircuits.Lens.Tiles

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


namespace Prism

variable {L H u v : Slot} {P ξ : ℝˢ} {p : HPrime}

namespace Dilates

variable (d : Dilates u v P)
include d

theorem scale : v.a / u.a = P := by rw [d.1,mul_div_cancel_right₀ _ u.a_pos.ne']

theorem pos : 0 < P := d.scale ▸ div_pos v.a_pos u.a_pos

theorem ratio : v.b/v.a = u.b/u.a := by
  rw [d.2.1,d.1,mul_div_mul_left _ _ d.pos.ne']

theorem ell : v.ell = u.ell := by
  have h := d.ratio
  standardize with h
  exact congrArg Real.log h

theorem mu : v.mu = P*u.mu := by rw [Slot.mu,d.ell,d.2.2,mul_assoc, Slot.mu]

theorem nu : v.nu = u.nu := by
  rw [Slot.nu,d.1,d.2.1,d.2.2,Slot.nu]
  field_simp [d.pos.ne']

end Dilates

namespace Cell

variable (c : Cell ξ L H u v)
include c

theorem left : u.RadSub L := c.1
theorem right : v.RadSub H := c.2.1
theorem lo : ξ ≤ u.ell := c.2.2.1
theorem hi : u.ell ≤ 2*ξ := c.2.2.2.1
theorem ratio : Dilates u v (H.a/L.a) := c.2.2.2.2
theorem dilates (d : Dilates L H P) : Dilates u v P := d.scale ▸ c.ratio
theorem ell : v.ell = u.ell := c.ratio.ell

theorem bond (d : Bond p L H) : Bond p u v := by
  obtain ⟨k,b,e⟩ := d
  exact ⟨k,b,c.dilates e⟩

end Cell


namespace Bond

variable (b : Bond p u v)
include b

theorem ratio : Dilates u v (v.a/u.a) := by
  obtain ⟨k,-,d⟩ := b
  rw [d.scale]; exact d

theorem le : u.a ≤ v.a := by
  obtain ⟨k,o,d⟩ := b
  rw [d.1]; exact le_mul_of_one_le_left u.a_pos.le o

omit b in
private theorem ofNat (p : HPrime) (k : ℤˢ) (e : 1 ≤ p.num ^ k) :
    ∃ i : ℕˢ, p.num ^ k = p.num ^ i := by
  have h : 1 < p.num := by trop
  standardize with e h
  have z : 0 ≤ k := (zpow_right_strictMono₀ h).le_iff_le.mp (by rwa [zpow_zero])
  exact ⟨k.toNat, by rw [←zpow_natCast,Int.toNat_of_nonneg z]⟩

theorem characterized :
    ∃ k : ℕˢ, Dilates u v (p.num ^ k) := by
  obtain ⟨k,o,d⟩ := b
  obtain ⟨i,e⟩ := ofNat p k o
  exact ⟨i,e ▸ d⟩

omit b in
theorem create {k : ℕˢ} (d : Dilates u v (p.num ^ k)) : Bond p u v := by
  have e : p.num ^ (k : ℤˢ) = p.num ^ k := by standardize; exact zpow_natCast ..
  refine ⟨k,?_,by simpa only [e]⟩
  rw [e]
  have a : 1 ≤ p.num := by trop
  standardize with a
  exact one_le_pow₀ a


variable {z : Station}

theorem pairing (lt : u.a < v.a) (lo : z.Live u) (hi : z.Live v) (hp : z.Has p) :
    ∃ k, z.Pairing u v p k := by
  obtain ⟨k,d⟩ := b.characterized
  refine ⟨k,lo,hi,hp,?_,d.1,d.2.1⟩
  by_contra! hk
  have a : p.num ^ k = 1 := by
    standardize with hk
    rw [Nat.eq_zero_of_le_zero hk,pow_zero]
  rw [d.1,a,one_mul] at lt
  exact lt.false

theorem fits {w : ℝˢ} (wp : 0 ≤ w) (cap : w ≤ u.t*p.log)
    (lo : z.Live u) (hi : z.Live v) (hp : z.Has p)
    (wbar : w ≤ z.d.v^4) (hbar : (u.t*p.log-w)/u.b ≤ z.bar) :
    (aperture p w u).Fits z u ∧ (aperture p w u).Fits z v := by
  have band : u.b ≤ u.a*p.num := by
    rw [mul_comm]; exact u.b_le.trans
      (mul_le_mul_of_nonneg_right (by trop) u.a_pos.le)
  have ok : (aperture p w u).OK z :=
    ⟨hp,u.a_pos,u.lt.le,band,wp,wbar,
      div_nonneg (sub_nonneg.mpr cap) u.b_pos.le,hbar⟩
  have p0 : p.num ^ (0 : ℤˢ) = 1 := by standardize; exact zpow_zero _
  obtain ⟨k,o,d⟩ := b
  have eq : w + (aperture p w u).h*u.b = u.t*p.log := by
    dsimp only [aperture]
    rw [div_mul_cancel₀ _ u.b_pos.ne']
    ring
  refine ⟨⟨ok,lo,⟨0,?_,?_⟩,eq.le⟩, ⟨ok,hi,⟨k,?_,?_⟩,?_⟩⟩
  · simp [aperture,p0]
  · simp [aperture,p0]
  · rw [d.1,mul_comm]; rfl
  · rw [d.2.1,mul_comm]; rfl
  · rw [d.2.1,d.2.2,mul_assoc]
    change w + (aperture p w u).h * _ ≤ p.num ^ k * (u.t*p.log)
    rw [←eq, mul_add, mul_left_comm (p.num ^ k) (aperture p w u).h]
    exact add_le_add (le_mul_of_one_le_left wp o) le_rfl

end Bond
end Prism
end OAI.NumberTheory.RankCircuits.Square
