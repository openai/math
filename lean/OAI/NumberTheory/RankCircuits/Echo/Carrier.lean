/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.SQ.Travel
public import OAI.NumberTheory.RankCircuits.Echo.Contact

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ.Setup
open NSA HX Growth Square HX.Obj Square.Aperture Square.Curve
open scoped Square.CastFees HX.Sizes
set_option synthInstance.maxSize 4096


variable {z : Station} {k : Setup z}

/-- Pull to a section of any size up to W. -/
@[trop_unfold] def Filament (k : Setup z) (v : ℝˢ) := 0 ≤ v ∧ v ≤ k.W.v

variable {v : ℝˢ} {Z X : k.space.Flag} {C : ℝˢ}

theorem Filament.width (h : k.Filament v) : z.Width v := by trop

def Filament.cutMap (h : k.Filament v) : CutMap k.space (z.V v) where
  toFun := k.source v
  mono := k.source_mono v
  top := k.source_top v
  bot := k.source_bot h.width (by trop)
  legal := by legal

theorem Filament.cut (h : k.Filament v) (Z t) :
    (h.cutMap.map Z).cut t = k.source v (Z.cut t) := rfl

variable [Tight]


theorem Filament.lossMod (h : k.Filament v) {U} (fixed : k.Fixed U) (m : k.f.Mod (k.debt U)) :
    k.f.Mod (k.loss v U) := by
  xrtrop only [Tight.loss_nonneg fixed h.1 (by trop), Tight.loss_le fixed h.1 h.2,m]

theorem Filament.lossTiny (h : k.Filament v) {U} (fixed : k.Fixed U) (m : k.W.Tiny (k.debt U)) :
    k.W.Tiny (k.loss v U) := by
  xrtrop only [Tight.loss_nonneg fixed h.1 (by trop), Tight.loss_le fixed h.1 h.2,m]

theorem Filament.mod_degree (h : k.Filament v) {U} (u : k.Clean C U) :
    k.W.Mod ((z.sec v).d (k.source v U)) := by
  have a := Tight.source_lower u.toRegular h.1 (by trop)
  have m := u.mod_height
  xrtrop only [a,m,u.small,h,h.lossMod u.fixed u.mod_debt,
    z.sec_upper (k.source v U)]

/-- Sections of macroscopic width. -/
@[trop_unfold] def LongSpan (k : Setup z) (v : ℝˢ) := k.Filament v ∧ k.W.v ≤ 2*v

namespace LongSpan
variable (h : k.LongSpan v)
include h

omit [Tight] in
theorem unit : (z.V v).volumeUnit = z.G.res v := by
  have d := z.dim_V h.1.width
  rw [Obj.volumeUnit_eq _ (by xrtrop), d]


theorem upper {U} (u : k.Fixed U) :
    (k.source v U).dim / (z.V v).volumeUnit ≤ₐ[z.G.res k.f.v] U.dim / k.space.volumeUnit := by
  rw [h.unit,k.unit_space]
  xrtrop only [h,k.loss_eq h.1.width U,Tight.loss_nonneg u h.1.1 (by trop)]

theorem dim {U} (u : k.Fixed U) (m : k.f.Mod (k.debt U)) :
    (k.source v U).dim / (z.V v).volumeUnit =ₐ[z.G.res k.f.v] U.dim / k.space.volumeUnit := by
  rw [h.unit,k.unit_space]
  xrtrop only [h,k.loss_eq h.1.width U,h.1.lossMod u m]

theorem leak {U V} (u : k.Fixed U) (v' : k.Fixed V) (m : k.f.Mod (k.debt V)) :
    (k.source v U).leak (k.source v V) / (z.V v).volumeUnit
      ≤ₐ[z.G.res k.f.v] U.leak V / k.space.volumeUnit := by
  have l : k.source v U ⊔ k.source v V ≤ k.source v (U ⊔ V) :=
    sup_le (k.source_mono v le_sup_left) (k.source_mono v le_sup_right)
  have a := div_le_div_of_nonneg_right (Sub.dim_mono l) (z.V v).volumeUnit_pos.le
  rw [Sub.leak_eq,Sub.leak_eq,sub_div,sub_div]
  trop -triggers only [a,h.upper (u.sup v'),h.dim v' m]

open scoped OAI.NumberTheory.RankCircuits.Foam in
theorem degree {U} (u : k.Clean C U) :
    k.globalSec.d U / z.G.res k.len ≤ₐ[z.G.res k.f.v]
      (z.sec v).d (k.source v U) / z.G.res v := by
  foam only [h]
  have pos : 0 < v := by trop
  have tiny : k.f.Tiny v⁻¹ := by trop
  have gap : k.f.v ≼ k.W.v := by trop
  xtrop -triggers only [pos,tiny,gap,Tight.source_lower u.toRegular h.1.1 (by trop),u.small,h.1.lossMod u.fixed u.mod_debt]


theorem tr (u : k.CleanFlag C Z) :
    (h.1.cutMap.map Z).tr / z.G.res v =ₐ[z.G.res k.f.v] Z.ntr := by
  rw [←h.unit,←Flag.ntr_eq]
  exact Flag.SameDistribution.ntr
    ⟨by trop, u.fits.map _, u.fits,fun t => h.dim (u.cut t).fixed (u.cut t).mod_debt⟩

private theorem over (u : k.FixedFlag Z) (b : k.FixedFlag X)
    (m : ∀ t, k.f.Mod (k.debt (X.cut t))) :
    (h.1.cutMap.map Z).over (h.1.cutMap.map X) / (z.V v).volumeUnit
      ≤ₐ[z.G.res k.f.v] Z.over X / k.space.volumeUnit := by
  layer t
  by_cases e : k.f.Mod t
  · right
    exact ⟨h.leak (u.cut t) (b.cut t) (m t),by rtrop only [e]⟩
  · left
    rw [(u.fits.map _).far e,(b.fits.map _).far e,u.fits.far e,b.fits.far e]
    simp

theorem nowe (u : k.FixedFlag Z) (b : k.FixedFlag X)
    (m : ∀ t, k.f.Mod (k.debt (X.cut t))) (a : z.G.R) (ma : k.f.Mod a) :
    (h.1.cutMap.map Z).nowe (h.1.cutMap.map X) a
      ≤ₐ[z.G.res k.f.v] Z.nowe X a := by
  rw [Flag.nowe_eq,Flag.nowe_eq,Flag.owe_eq_val,Flag.owe_eq_val,←CutMap.map_shift]
  exact h.over ⟨u.fits.shift ma, fun _ => by rw [Flag.cut_shift]; exact u.cut _⟩ b m


theorem d_sq (u : k.CleanFlag C Z) (b : k.FixedFlag X)
    (m : ∀ t, k.f.Mod (k.debt (X.cut t))) :
    (h.1.cutMap.map Z).d (h.1.cutMap.map X) ^ 2 / z.G.res v
      ≤ₐ[z.G.res k.f.v] Z.nd X ^ 2 := by
  rw [←h.unit,←Flag.nd_sq]
  nth_rw 1 [←one_mul ((h.1.cutMap.map Z).nd _ ^ 2)]
  rw [←one_mul (Z.nd X ^ 2)]
  apply Flag.nd_sq_le_approx (by trop) (u.fits.map _) (b.fits.map _) zero_le_one zero_le_one
  · intro t mt _
    rw [one_mul,one_mul]
    exact h.nowe u.fixed b m t mt
  · intro t mt _
    rw [one_mul,one_mul]
    exact h.nowe b u.fixed (fun t => (u.cut t).mod_debt) t mt

open Square.Curve.Bundle in
theorem height (u : k.CleanFlag C Z) :
    - (z.sec v).dg (h.1.cutMap.map Z) / z.G.res v ≤ₐ[z.G.res k.f.v] k.height Z := by
  unfold Setup.height
  rw [neg_div,neg_div]
  layer t
  by_cases e : k.f.Mod t
  · right; refine ⟨?_,by rtrop only [e]⟩
    rw [h.1.cut,Flag.cut_zero,Flag.cut_zero]
    split
    · rw [d_top,d_top,k.globalSec_vol,z.sec_vol, sub_zero,sub_zero]
      trop -triggers only [h.degree (u.cut t)]
    · rw [d_bot,d_bot,sub_zero,sub_zero]
      trop -triggers only [h.degree (u.cut t)]
  · left
    rw [(u.fits.map _).far e,u.fits.far e]
    simp

end LongSpan
end OAI.NumberTheory.RankCircuits.SQ.Setup
