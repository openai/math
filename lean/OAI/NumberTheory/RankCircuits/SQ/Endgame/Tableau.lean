/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Endgame.Money
public import OAI.NumberTheory.RankCircuits.SQ.Eng.Contract
public import OAI.NumberTheory.RankCircuits.SQ.Relay.Family

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Eng

open Growth NSA Tally HX HX.Obj Square Square.Curve Setup Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums Sweep.SumPlus

variable {z : Station} {k : Setup z} {I : Type} [Fintype I]
/-- Basic ENG data. One board with payment. -/
structure Tableau (k : Setup z) (I : Type) [Fintype I] extends Board z I where
  m : Scale
  ε : ℝˢ
  lam : ℝˢ
  b : ℝˢ
  τ : ℝˢ
  a : Slot
  X : k.space.Flag
  Y : k.space.Flag
  xa : (z.X a).Flag
  ya : (z.X a).Flag
  x : toBoard.Flags
  y : toBoard.Flags
  valid : toBoard.Valid k m ε lam b a X Y xa ya x y
  pay : AnchorPay k m ε lam τ a xa ya

namespace Tableau

variable (t : Tableau k I)

/-- A main slot setting. -/
abbrev Flag (i) := (z.X (t.s i)).Flag
/-- Anchor setting. -/
abbrev AN := (z.X t.a).Flag

@[scoped trop_trigger Scale.v] theorem scales :
    1 ≺ t.m.v ∧ ⊥ < t.m ∧ t.m < k.g := by
  xtrop only [t.valid.weather.scales]

@[scoped trop_trigger ε] theorem movement :
    0 < t.ε ∧ t.ε ≺ 1 ∧ t.m.Mod t.ε⁻¹ := t.valid.weather.movement
@[scoped trop_trigger lam] theorem slope :
    0 < t.lam ∧ t.lam ≼ 1 ∧ 1 ≼ t.lam := t.valid.weather.slope
@[scoped trop_trigger b] theorem slow :
    0 < t.b ∧ 1 ≺ t.b ∧ t.b * t.ε ≺ 1 := t.valid.weather.slow
@[scoped trop_trigger τ] theorem allow :
    t.τ ≼ 1 := t.pay.1

@[scoped trop_trigger Board.p] theorem freq (i) :
    0 < t.p i ∧ t.p i ≤ 1/4 ∧ 1 ≼ t.p i := t.valid.fair.active i
@[scoped trop_trigger Board.d] theorem radius (i) :
    0 < t.d i ∧ t.d i ≼ t.ε ∧ t.ε ≼ t.d i := t.valid.fair.radius i

theorem good_m (i) : (t.s i).Good t.m := by
  xtrop only [t.valid.fair.freq i,t.valid.fair.broad i,t.valid.fair.thickness i]

theorem good (i) : (t.s i).Good k.g := by xtrop only [t.good_m i]

@[scoped trop_trigger Slot.mu] theorem volume (i) :
    0 < (t.s i).mu ∧ (t.s i).mu ≼ t.ε ∧ t.ε ≼ (t.s i).mu := by
  xtrop only [t.valid.fair.freq i,t.valid.fair.broad i,t.valid.fair.thickness i]

@[scoped trop_trigger Slot.nu] theorem width (i) :
    0 < (t.s i).nu ∧ (t.s i).nu ≼ t.ε ∧ t.ε ≼ (t.s i).nu := by
  xtrop only [t.valid.fair.freq i,t.valid.fair.broad i,t.valid.fair.thickness i]

@[scoped trop_trigger Fixture.tax] theorem due (i) :
    (t.s i).mu * (t.s i).nu ≤ 2 * k.tax (t.s i) ∧ k.tax (t.s i) ≼ t.ε ^ 2 := by
  xtrop +cash only [t.valid.fair.freq i,t.valid.fair.broad i,t.valid.fair.thickness i,
    show k.tax (t.s i) = k.K * (t.s i).self from rfl]

/-- Vertical weight. -/
def vw (i) := t.α i * (t.s i).mu
/-- Horizontal weight. -/
def hw (i) := t.α i * (t.s i).nu
/-- Main blemish. -/
def blot (i) := t.p i * k.tax (t.s i)

@[scoped trop_trigger vw] theorem vw_size (i) :
    0 < t.vw i ∧ t.vw i ≼ 1 ∧ 1 ≼ t.vw i := by
  unfold vw; xtrop

@[scoped trop_trigger hw] theorem hw_size (i) :
    0 < t.hw i ∧ t.hw i ≼ 1 ∧ 1 ≼ t.hw i := by
  unfold hw; xtrop

@[scoped trop_trigger blot] theorem blot_size (i) :
    0 ≤ t.blot i ∧ t.blot i ≼ t.ε ^ 2 := by
  unfold blot; xtrop

theorem hw_d (i) : t.hw i * t.d i = t.p i * (t.s i).nu / 2 := by
  unfold hw Board.α; field_simp [(t.radius i).1.ne']
theorem vw_d (i) : t.vw i * t.d i = t.p i * (t.s i).mu / 2 := by
  unfold vw Board.α; field_simp [(t.radius i).1.ne']

theorem blot_lower (i) :
    (t.hw i * t.d i) * (t.vw i * t.d i) ≤ t.blot i := by
  rw [hw_d,vw_d,blot]; xtrop +cash [t.p i * k.tax (t.s i), t.p i * ((t.s i).mu * (t.s i).nu)]

/-- Unscaled horizontal, vertical and blemish totals. -/
def H := ∑ i, t.hw i * t.d i
def V := ∑ i, t.vw i * t.d i
def J := ∑ i, t.blot i

@[scoped trop_trigger H] theorem H_size : 0 ≤ t.H ∧ t.H ≼ t.ε :=
  ⟨Finset.sum_nonneg (fun _ _ => by xtrop), growth_sum _ (fun _ => by xtrop)⟩
@[scoped trop_trigger V] theorem V_size : 0 ≤ t.V ∧ t.V ≼ t.ε :=
  ⟨Finset.sum_nonneg (fun _ _ => by xtrop), growth_sum _ (fun _ => by xtrop)⟩
@[scoped trop_trigger J] theorem J_size : 0 ≤ t.J ∧ t.J ≼ t.ε ^ 2 :=
  ⟨Finset.sum_nonneg (fun _ _ => by xtrop), growth_sum _ (fun _ => by xtrop)⟩

theorem h_eq : t.h t.ε = t.H / t.ε := by
  simp only [Board.h,H,Finset.sum_div,hw_d,div_div]
theorem v_eq : t.v t.ε = t.V / t.ε := by
  simp only [Board.v,V,Finset.sum_div,vw_d,div_div]
theorem j_eq : t.j k t.ε = t.J / t.ε ^ 2 := by
  simp only [Board.j,Board.blemish,J,blot,Finset.sum_div]

@[scoped trop_trigger Slot.mu] theorem thin : t.m.Tiny t.a.mu :=
  t.valid.anchor.thin.1
@[scoped trop_trigger Slot.nu] theorem deep : t.m.Tiny t.a.nu⁻¹ :=
  t.valid.anchor.deep
@[scoped trop_trigger Fixture.tax] theorem cheap :
    t.m.Tiny (k.tax t.a / t.a.nu) := t.valid.anchor.cheap

/-- Unscaled score. -/
def gain (i) (T R : t.Flag i) :=
  t.vw i * (price k t.lam (t.s i) (t.x i) R - price k t.lam (t.s i) (t.x i) T)

theorem score_eq (i T R) :
    t.score k t.ε t.lam i (t.x i) R T = t.gain i T R / t.ε ^ 2 := rfl

/-- Sweep pitch. -/
def η := k.pitch t.m.v

theorem vol_live : k.Live t.m.v := by xtrop

@[scoped trop_trigger η] theorem fine :
    0 < t.η ∧ k.g.Tiny t.η ∧ k.f.Mod t.η⁻¹ := k.pitch_spec t.vol_live

/-- Radius rounded up to pitch. -/
def r (i) := hnceil (t.d i / t.η) * t.η

@[scoped trop_trigger r] theorem r_eq (i) :
    t.d i ≤ t.r i ∧ t.r i =ₐ[t.m.v] t.d i := by
  unfold r; xtrop +cash

theorem r_mark (i) : Mark t.η (t.r i) := mark_mul _

theorem mark : Mark t.η t.m.v := (k.pitchRail t.vol_live).mark

theorem mark_ofNat (n : ℕ) : Mark t.η ((n : ℝˢ)*t.m.v) :=
  t.mark.trans (by simpa using mark_mul (ε := t.m.v) (n:ℕˢ))

end Tableau

end OAI.NumberTheory.RankCircuits.SQ.Eng
