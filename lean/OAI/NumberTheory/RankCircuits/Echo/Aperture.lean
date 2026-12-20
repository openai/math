/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.API

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


/-- Rectangle aperture: prime, arc endpoints, width and depth. -/
@[ext] structure Aperture where
  p : HPrime
  a : ℝˢ
  b : ℝˢ
  w : ℝˢ
  h : ℝˢ

namespace Aperture

abbrev codingSpace (α : Type*) {S : Space} [Law α S] := S

instance : Law Aperture (codingSpace (HPrime × ℝˢ × ℝˢ × ℝˢ × ℝˢ)) :=
  Law.pull (fun r => (r.p,r.a,r.b,r.w,r.h))

instance : AllLegal Aperture :=
  ⟨fun r I => ⟨legal_all r.p I, legal_all r.a I, legal_all r.b I,
               legal_all r.w I, legal_all r.h I⟩⟩

@[legal] theorem legal_mk : Legal mk := by
  legal_intro I p hp a ha b hb w hw h hh
  exact ⟨hp,ha,hb,hw,hh⟩

@[legal] theorem legal_p : Legal p := by legal_intro I r hr; exact hr.1
@[legal] theorem legal_a : Legal a := by legal_intro I r hr; exact hr.2.1
@[legal] theorem legal_b : Legal b := by legal_intro I r hr; exact hr.2.2.1
@[legal] theorem legal_w : Legal w := by legal_intro I r hr; exact hr.2.2.2.1
@[legal] theorem legal_h : Legal h := by legal_intro I r hr; exact hr.2.2.2.2

variable (r : Aperture) (z : Station) (s : Slot)

def mass := hlog (r.b/r.a) / r.p.log


@[internal] def align (a b c d r : ℝˢ) : Prop :=
  ∃ k : ℤˢ, c = a * r ^ k ∧ d = b * r ^ k

@[legal] theorem legal_align : Legal align := by
  rw [show align = fun a b c d r : ℝˢ => ★(∃ k : ℤ, c = a * r ^ k ∧ d = b * r ^ k)
      by funext a b c d r;apply propext;standardize;rfl]
  legal

/-- Alignment convention: slot endpoints = aperture endpoints times a common prime power. -/
def Aligned : Prop := align r.a r.b s.a s.b r.p.num

@[trop_unfold] def OK : Prop := z.Has r.p ∧ 0 < r.a ∧ r.a ≤ r.b ∧ r.b ≤ r.a*r.p.num ∧
  0 ≤ r.w ∧ r.w ≤ z.d.v^4 ∧ 0 ≤ r.h ∧ r.h ≤ z.bar

@[trop_unfold] def Fits : Prop := r.OK z ∧ z.Live s ∧ r.Aligned s ∧
  r.w + r.h*s.b ≤ s.t*r.p.log

def depth : z.G.R := z.G.res' (min z.bar (max 0 r.h)) (by trop)

@[legal] theorem legal_mass : Legal mass := by unfold mass; legal
@[legal] theorem legal_Aligned : Legal Aligned := by unfold Aligned; legal
@[legal] theorem legal_OK : Legal (fun r => OK r z) := by unfold OK; legal
@[legal] theorem legal_Fits : Legal (fun r => Fits r z) := by unfold Fits; legal
@[legal] theorem legal_depth : Legal (fun r => depth r z) := by unfold depth; legal

section

def blind : (z.Vy r.w r.p).Sub :=
  (z.arc r.p r.w r.a r.b).preimage ((z.Vy r.w r.p).rollIm (r.depth z))

@[implicit_reducible] def chamber : z.H.Obj := (r.blind z).quo

def panel : z.Vy r.w r.p ⟶ₕ r.chamber z := (r.blind z).proj

@[legal] theorem legal_blind : Legal (fun r => blind r z) := by unfold blind; legal
@[legal] theorem legal_chamber : Legal (fun r => chamber r z) := by unfold chamber; legal
@[legal] theorem legal_panel : Legal (fun r => panel r z) := by unfold panel; legal

theorem panel_surj : (r.panel z).Surjective := (r.blind z).proj_surjective
theorem panel_ker : (r.panel z).ker = r.blind z := by simp [panel]

end

variable {r z s}

theorem OK.has (h : r.OK z) : z.Has r.p := h.1
theorem OK.pos (h : r.OK z) : 0 < r.a := h.2.1
theorem OK.le (h : r.OK z) : r.a ≤ r.b := h.2.2.1
theorem OK.band (h : r.OK z) : r.b ≤ r.a*r.p.num := h.2.2.2.1

theorem OK.width (h : r.OK z) : z.Width r.w := by rtrop
theorem OK.depth (h : r.OK z) : r.depth z = z.G.res r.h := by
  apply congrArg z.G.res; trop

theorem depth_nonneg (r z) : 0 ≤ depth r z := by unfold depth Scale.res'; rtrop

theorem depth_le (r z) : depth r z ≤ z.B := by unfold depth Scale.res' Params.B; rtrop

theorem Fits.ok (h : r.Fits z s) : r.OK z := h.1
theorem Fits.live (h : r.Fits z s) : z.Live s := h.2.1
theorem Fits.aligned (h : r.Fits z s) : r.Aligned s := h.2.2.1

theorem Aligned.ratio (h : r.Aligned s) : r.b/r.a = s.b/s.a := by
  obtain ⟨k,ha,hb⟩ := h
  rw [ha,hb, mul_div_mul_right]
  intro he
  rw [he,mul_zero] at ha; exact s.a_pos.ne' ha

theorem Aligned.mass (h : r.Aligned s) : r.mass = s.ell / r.p.log := by
  unfold Aperture.mass
  rw [h.ratio]
  congr 1
  standardize; rfl

theorem OK.mass (h : r.OK z) : 0 ≤ r.mass ∧ r.mass ≤ 1 := by
  have lo : 1 ≤ r.b/r.a := (le_div_iff₀ h.pos).mpr (by simpa using h.le)
  have hi : r.b/r.a ≤ r.p.num :=
    (div_le_iff₀ h.pos).mpr (h.band.trans_eq (mul_comm _ _))
  have hp : 0 < r.p.log := by trop
  unfold Aperture.mass
  generalize r.b/r.a = x at *
  generalize r.p = p at *
  standardize with lo hi hp
  exact ⟨div_nonneg (Real.log_nonneg lo) hp.le,
    (div_le_one hp).mpr (Real.log_le_log (zero_lt_one.trans_le lo) hi)⟩

end Aperture
end OAI.NumberTheory.RankCircuits.Square
