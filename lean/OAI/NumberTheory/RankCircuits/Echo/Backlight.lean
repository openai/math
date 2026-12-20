/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Echo.Screen
public import OAI.NumberTheory.RankCircuits.XTrop.Residue

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


namespace Aperture

@[trop_unfold] def Backlit (r : Aperture) (z : Station) (g : Scale) (s : Slot) :=
  r.Fits z s ∧ g ≤ z.u ∧ g.Mod r.w ∧ g.Mod r.h ∧
  s.mu =ₐ[g.v] r.w * r.mass

variable {z : Station} {g f : Scale} {r : Aperture} {s : Slot}

private theorem place (a q p : ℝˢ) (ha : 0 < a) (hq : 0 < q) (hp : 1 < p) :
    ∃ k : ℤˢ, a * p ^ k ≤ q ∧ q ≤ a * p ^ k * p ∧ 0 < p ^ k := by
  standardize with ha hq hp
  obtain ⟨k,h₁,h₂⟩ := exists_mem_Ico_zpow (div_pos hq ha) hp
  refine ⟨k, (le_div_iff₀' ha).mp h₁, ?_, zpow_pos (zero_lt_one.trans hp) _⟩
  simpa only [zpow_add_one₀ (zero_lt_one.trans hp).ne',mul_assoc]
    using (div_le_iff₀' ha).mp h₂.le

theorem OK.backlight (h : r.OK z) (gf : g < f) (fu : f ≤ z.u)
    (pm : g.Mod r.p.num) (wm : g.Mod r.w) (wn : ¬g.Tiny r.w)
    (hm : g.Mod r.h) (rm : ¬g.Tiny r.mass) (narrow : r.b ≤ 2*r.a) :
    ∃ s : Slot, s.Good f ∧ r.Backlit z g s := by
  obtain ⟨k,low,high,pos⟩ := place r.a f.v⁻¹ r.p.num h.pos (by trop) (by trop)

  have ab : r.a < r.b := by
    apply h.le.lt_of_ne
    intro e
    apply rm
    rw [Aperture.mass, ←e, div_self h.pos.ne']
    have : hlog 1 = 0 := by standardize; exact Real.log_one
    rw [this]
    trop
  let I := HB.mk (r.a * r.p.num ^ k) (r.b * r.p.num ^ k)
    (mul_pos h.pos pos) (mul_lt_mul_of_pos_right ab pos)
  let s := Slot.mk I ((r.w + r.h * I.b) / r.p.log)
    (by trop only [h,wn])
    (by simp only [I,HB.a_mk,HB.b_mk]; rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right narrow pos.le)
  have sa : s.a = r.a*r.p.num ^ k := by simp [Slot.a,s,I]
  have sb : s.b = r.b*r.p.num ^ k := by simp [Slot.b,s,I]
  have al : r.Aligned s := ⟨k,sa,sb⟩
  have eq : s.t = (r.w + r.h*s.b)/r.p.log := by simp [s, Slot.b]
  rw [←sa] at low high
  have good : s.Good f := by trop only [eq,h,wn,low,high,al.mass,gf,wm,hm,pm,rm]
  refine ⟨s,good, ⟨h, by trop only [good,fu], al, ?_⟩, gf.le.trans fu, wm, hm, ?_⟩
  · rw [eq,div_mul_cancel₀ _ (by trop : r.p.log ≠ 0)]
  · rw [Slot.mu,eq,al.mass]
    rw [div_mul_eq_mul_div, mul_div_assoc, add_mul]
    trop only [low,hm,gf]


namespace Backlit

theorem fits (h : r.Backlit z g s) : r.Fits z s := h.1

theorem crop (h : r.Backlit z g s) {t} (t0 : 0 ≤ t) (tr : t ≤ r.h) :
    (r.crop r.w t).Backlit z g s := by
  have c : r.CanTrim z r.w t := ⟨h.1.1, by trop⟩
  have m : g.Mod t := by trop
  exact ⟨c.crop_fits h.1, h.2.1, h.2.2.1, m, h.2.2.2.2⟩


theorem dim (h : r.Backlit z g s) :
    (r.chamber z).dim =ₐ[z.G.res g.v] r.depth z * (z.X s).dim := by
  have hmb := h.fits.ok.mass
  rw [h.fits.ok.dim, h.fits.ok.depth, z.dim_X h.fits.live]
  obtain ⟨-,gu,wm,hm,e⟩ := h
  xrtrop only [gu,wm,hm,e,hmb]

theorem φCut_dim (h : r.Backlit z g s) (U) :
    (r.φCut z s U).dim =ₐ[z.G.res g.v] r.depth z * U.dim := by
  have x := h.fits.φCut_leak U ⊥
  have y := h.fits.φCut_leak ⊤ U
  have top : r.φCut z s ⊤ = ⊤ := h.fits.φMap.top
  have bot : r.φCut z s ⊥ = ⊥ := h.fits.φMap.bot
  rw [top, Obj.Sub.top_leak, Obj.Sub.top_leak] at y
  rw [bot, Obj.Sub.leak_bot, Obj.Sub.leak_bot] at x
  rw [mul_sub] at y
  rtrop only [x,y,h.dim,h.2.1]

end Backlit
end Aperture
end OAI.NumberTheory.RankCircuits.Square
