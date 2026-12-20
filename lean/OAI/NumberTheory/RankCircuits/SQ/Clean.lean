/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Project

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes

variable {z : Station} (k : Setup z)

/-- Source cut at width b, by evaluation. -/
def source (b) (Z : k.space.Sub) := (z.ev k.B b).preimage Z

/-- Length deficit of the source. -/
def loss (b : ℝˢ) (Z : k.space.Sub) : z.G.R :=
  (z.V b).dim * (Z.dim / k.space.dim) - (k.source b Z).dim

/-- Length deficit at expansion width. -/
abbrev debt := k.loss k.W.v

/-- Stable global cut with controlled slope everywhere away from it. -/
structure Regular (C : ℝˢ) (Z : k.space.Sub) : Prop where
  fixed : k.Fixed Z
  nonneg : 0 ≤ C
  small : k.f.Mod C
  bound (U : k.space.Sub) :
    k.globalSec.d U ≤ₐ[k.T.v] k.globalSec.d Z + C * Z.delta U

/-- A regular cut that packs with affordable length deficit. -/
structure Clean (C : ℝˢ) (Z : k.space.Sub) : Prop extends k.Regular C Z where
  mod_debt : k.f.Mod (k.debt Z)

/-- Evaluation followed by expansion twist. -/
def enter (s : Slot) : z.V k.W.v ⟶ₕ z.X s :=
  (z.ver s (z.powMat k.p₀ (- (k.offset : ℤˢ)))).comp (z.ev s k.W.v)

def enterY (s : Slot) (p : HPrime) : z.Vy k.W.v p ⟶ₕ z.Y s p (k.coat p) :=
  (z.verY s p .canon (k.coat p) (z.powMat k.p₀ (- (k.offset : ℤˢ)))).comp
    (z.ey s p k.W.v)

/-- Loose representative on a slot. -/
def loose (s : Slot) (Z : k.space.Sub) :=
  (k.enter s).image (k.source k.W.v Z)

section

@[legal] theorem legal_source : Legal k.source := by unfold source; legal
@[legal] theorem legal_loss : Legal k.loss := by unfold loss; legal
@[legal] theorem legal_debt : Legal k.debt := by unfold debt; legal
@[legal] theorem legal_enter : Legal k.enter := by unfold enter; legal
@[legal] theorem legal_enterY : Legal k.enterY := by unfold enterY; legal
@[legal] theorem legal_loose : Legal k.loose := by unfold loose; legal

end

theorem exp_width : z.Width k.W.v := by trop

variable {b : ℝˢ}

theorem loss_eq (hb : z.Width b) (Z) :
    k.loss b Z = z.G.res b * (Z.dim / z.G.res k.len) - (k.source b Z).dim := by
  rw [loss,z.dim_V hb,k.dim_space]

theorem debt_eq (Z) :
    k.debt Z = k.corr.c * Z.dim - (k.source k.W.v Z).dim := by
  rw [debt,k.loss_eq k.exp_width]
  change _ = (z.G.res k.m)⁻¹ * _ - _
  have e : z.G.res k.len = z.G.res k.m * z.G.res k.W.v := by
    rw [k.len_eq,Scale.res_mul (by trop) (by trop)]
  rw [e]
  have p : z.G.res k.W.v ≠ 0 := by xrtrop
  field_simp

theorem source_mono (b) : Monotone (k.source b) :=
  fun _ _ h => (z.ev k.B b).preimage_mono h

@[simp] theorem source_top (b) : k.source b ⊤ = ⊤ := by simp [source]

theorem source_bot (hb : z.Width b) (le : b ≤ k.len) : k.source b ⊥ = ⊥ := by
  have e := z.ev_inj k.live_B hb (by change b ≤ₐ[z.G.v] k.len; trop only [le])
  simpa [source] using Hom.ker_eq_bot_iff.mpr e

theorem loss_top (b) : k.loss b ⊤ = 0 := by
  have h : k.space.dim ≠ 0 := by xrtrop
  rw [loss,source_top,Sub.dim_top,Sub.dim_top,div_self h,mul_one,sub_self]

theorem loss_bot (hb : z.Width b) (le : b ≤ k.len) : k.loss b ⊥ = 0 := by
  simp [loss,k.source_bot hb le]

@[simp] theorem debt_top : k.debt ⊤ = 0 := k.loss_top _

@[simp] theorem debt_bot : k.debt ⊥ = 0 := k.loss_bot k.exp_width (by trop)

theorem loose_mono (s) : Monotone (k.loose s) :=
  fun _ _ h => (k.enter s).image_mono (k.source_mono _ h)

@[simp] theorem loose_bot (s) : k.loose s ⊥ = ⊥ := by
  rw [loose, k.source_bot k.exp_width (by trop), Hom.image_bot]

variable {s : Slot}

theorem neg_fare : z.fare k.p₀ (- (k.offset : ℤˢ)) = -z.fare k.p₀ k.offset := by
  xtrop +cash only []

theorem enter_surj (hs : s.Good k.f) : (k.enter s).Surjective := by
  have live : z.Live s := by trop
  exact ((z.action live).pow_bijective (by trop only [k.neg_fare])).2.comp (z.ev_surj live k.exp_width (by trop))

theorem loose_top (hs : s.Good k.f) : k.loose s ⊤ = ⊤ := by
  rw [loose,k.source_top,Hom.image_top]
  exact Hom.range_eq_top_iff.mpr (k.enter_surj hs)

variable {X : k.space.Sub} {C C' : ℝˢ}

theorem clean_bot (p : 0 ≤ C) (m : k.f.Mod C) : k.Clean C ⊥ where
  fixed := ScalarStableFor.bot
  nonneg := p
  small := m
  bound U := by rw [Bundle.d_bot]; xrtrop only [k.globalSec_upper U,p]
  mod_debt := by rw [debt_bot]; rtrop

theorem clean_top (p : 0 ≤ C) (m : k.f.Mod C) : k.Clean C ⊤ where
  fixed := ScalarStableFor.top
  nonneg := p
  small := m
  bound U := by rw [Bundle.d_top,k.globalSec_vol]; xrtrop only [k.globalSec_upper U,p]
  mod_debt := by rw [debt_top]; rtrop

variable {k}

theorem Regular.mono (h : k.Regular C X) (le : C ≤ C') (m : k.f.Mod C') : k.Regular C' X :=
  ⟨h.fixed,h.nonneg.trans le,m,fun U => by xrtrop only [h.bound U,le]⟩

theorem Clean.up (h : k.Clean C X) (le : C ≤ C') (m : k.f.Mod C') : k.Clean C' X :=
  ⟨h.toRegular.mono le m,h.mod_debt⟩

theorem Regular.mod_height (h : k.Regular C X) :
    k.f.Mod ((k.globalSec.d X).val / k.len) := by
  have t := h.bound ⊥
  rw [Bundle.d_bot] at t
  xrtrop only [t,h.small,k.globalSec_upper X,k.dim_space]

theorem Regular.mod_d (h : k.Regular C X) : k.T.Mod (k.globalSec.d X) := by
  xtrop only [h.mod_height]

end OAI.NumberTheory.RankCircuits.SQ.Setup
