module
public import OAI.NumberTheory.RankCircuits.Echo.Bonds
public import OAI.NumberTheory.RankCircuits.Echo.Screen
public import OAI.NumberTheory.RankCircuits.XTrop.Residue

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


namespace Aperture

/-- A fully-dimensional aperture at scale m. -/
@[trop_unfold] def Solid (r : Aperture) (z : Station) (m : Scale) :=
  r.OK z ∧ m.Mod r.p.num ∧ m.Mod r.w ∧ ¬m.Tiny r.w ∧
    m.Mod r.h ∧ ¬m.Tiny r.h ∧ ¬m.Tiny r.mass

theorem Solid.ok {z : Station} {r : Aperture} {m : Scale} (h : r.Solid z m) :
    r.OK z := h.1

end Aperture

namespace Prism

variable {z : Station} {m : Scale} {ε ξ : ℝˢ} {p : HPrime}

/-- Scales for the layout and cell analysis. -/
@[trop_unfold] def Photo (z : Station) (m : Scale) (p : HPrime) (ε ξ : ℝˢ) :=
  m ≤ z.u ∧ z.Has p ∧ p.num ≼ 1 ∧
  0 < ε ∧ ε ≺ 1 ∧ m.Mod ε⁻¹ ∧
  0 < ξ ∧ ξ ≺ 1 ∧ m.Mod ξ⁻¹

/-- Band at appreciable frequency with log-size of order l and
thickness order ε. -/
@[trop_unfold] def Sized (ε l : ℝˢ) (s : Slot) :=
  1 ≼ s.a ∧ s.a ≼ 1 ∧ ε ≼ s.t ∧ s.t ≼ ε ∧ l ≼ s.ell ∧ s.ell ≼ l

variable {L H u v : Slot}

theorem Sized.rad {l} (s : Sized ε l L) (a : u.RadSub L)
    (lo : ξ ≼ u.ell) (hi : u.ell ≼ ξ) : Sized ε ξ u := by trop


theorem Cell.sizes (c : Cell ξ L H u v) (l : Sized ε 1 L) (h : Sized ε 1 H) :
    Sized ε ξ u ∧ Sized ε ξ v := by
  have lo : ξ ≼ u.ell := by trop [c.lo,c.hi]
  have hi : u.ell ≼ ξ := by trop [c.lo,c.hi]
  exact ⟨l.rad c.left lo hi,h.rad c.right (by rwa [c.ell]) (by rwa [c.ell])⟩

/-- Width security half of thickness-cost horizon. -/
@[trop_unfold] def SafeWidth (p : HPrime) (u : Slot) (m : Scale) (w : ℝˢ) :=
  0 < w ∧ m.Mod w⁻¹ ∧ w ≤ u.t*p.log/2

theorem Cell.safeWidth {w} (c : Cell ξ L H u v) (s : SafeWidth p L m w) :
    SafeWidth p u m w := by simpa only [SafeWidth,c.left.t]

namespace Photo

variable (t : Photo z m p ε ξ)
include t

theorem parent (u₁ : Sized ε 1 L) : L.Good m := by trop
theorem good (u₁ : Sized ε ξ u) : u.Good m := by trop

theorem horizon (u₁ : Sized ε 1 L) : 0 < L.t*p.log/2 ∧
    ε ≼ L.t*p.log/2 ∧ L.t*p.log/2 ≼ ε := by trop

variable {w : ℝˢ} (u₁ : Sized ε ξ u) (s : SafeWidth p u m w)
include u₁ s

theorem width : w ≼ ε := by trop

theorem depth :
    0 < (aperture p w u).h ∧ (aperture p w u).h ≼ ε ∧ ε ≼ (aperture p w u).h := by
  dsimp only [aperture]
  trop


theorem fits (v₁ : Sized ε ξ v) (b : Bond p u v) :
    (aperture p w u).Fits z u ∧ (aperture p w u).Fits z v := by
  refine b.fits (by trop) (by trop) (by trop) (by trop) t.2.1 (by trop) ?_
  change (aperture p w u).h ≤ z.bar
  trop only [t.depth u₁ s,t]

theorem low : (aperture p w u).Fits z u :=
  (t.fits u₁ s u₁ (Bond.create (k := 0) (by
    have e : p.num ^ (0 : ℕˢ) = 1 := by standardize; exact pow_zero _
    simp [Dilates,e]))).1

theorem mass :
    (aperture p w u).mass = u.ell / p.log ∧
    (aperture p w u).mass ≼ ξ ∧ ξ ≼ (aperture p w u).mass := by
  rw [(t.low u₁ s).aligned.mass]; dsimp only [aperture]
  trop

theorem solid : (aperture p w u).Solid z m := by
  refine ⟨(t.low u₁ s).ok, ?_⟩
  change m.Mod p.num ∧ m.Mod w ∧ ¬m.Tiny w ∧ _
  trop [t.mass u₁ s,t.depth u₁ s]

end Photo

/-- Frequency ratio via ν bounds. -/
theorem ratio (u : Slot) : 0 ≤ u.b/u.a - 1 ∧ u.b/u.a - 1 ≤ 2*u.ell := by
  have d : u.a⁻¹ - u.b⁻¹ ≤ u.ell/u.a := by
    have h := u.nu_bounds.2
    rw [Slot.nu,Slot.mu,mul_div_assoc] at h
    exact le_of_mul_le_mul_left h u.t_pos
  have i : 1 ≤ u.b/u.a ∧ u.b/u.a ≤ 2 :=
    ⟨(le_div_iff₀ u.a_pos).mpr (by simpa using u.lt.le),
      (div_le_iff₀ u.a_pos).mpr u.b_le⟩
  have j : u.b/u.a-1 ≤ u.b/u.a*u.ell := by
    have s := mul_le_mul_of_nonneg_left d u.b_pos.le
    rw [mul_sub, mul_inv_cancel₀ u.b_pos.ne', ←div_eq_mul_inv] at s
    exact s.trans_eq (by ring)
  exact ⟨sub_nonneg.mpr i.1,j.trans (mul_le_mul_of_nonneg_right i.2 u.ell_pos.le)⟩


theorem Photo.capacity {w} (t : Photo z m p ε ξ)
    (u₁ : Sized ε ξ u) (s : SafeWidth p u m w) :
    let c := (aperture p w u).h * (aperture p w u).mass
    c ≤ u.nu ∧ u.nu ≼ c ∧
    (u.nu - c)/u.nu ≼ ξ + w/ε := by
  have eq : (aperture p w u).h * (aperture p w u).mass =
      u.mu/u.b * (1 - w/(u.t*p.log)) := by
    rw [(t.mass u₁ s).1,Slot.mu]
    dsimp only [aperture]
    have p0 : 0 < p.log := by trop
    field_simp [p0.ne',u.b_pos.ne',u.t_pos.ne']
  have l : 0 ≤ w/(u.t*p.log) ∧ w/(u.t*p.log) ≤ 1/2 := by xtrop
  have spread : u.nu - u.mu/u.b ≼ u.nu * u.ell := by
    have e : u.mu/u.a = u.mu/u.b + u.mu/u.b*(u.b/u.a - 1) := by
      field_simp [u.a_pos.ne',u.b_pos.ne']
      ring
    xtrop only [e,ratio u]
  dsimp only
  rw [eq]
  xtrop only [t,u₁,s,l,spread]

end Prism
end OAI.NumberTheory.RankCircuits.Square
