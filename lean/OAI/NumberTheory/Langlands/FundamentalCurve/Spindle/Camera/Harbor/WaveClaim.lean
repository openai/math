module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.WavePrice
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.LitClaim
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.CameraHeat

/-!
# Horizontal comparison in the limit
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]
attribute [local instance_reducible] Sheet.col
open Entangle Filter Topology
variable {I : Type} {U : UFrame I} {Λ : Type} {H : S.Horizons}

variable {w : Tree} {J : Type} [Fintype J]

variable {D : Ac.{0}} [Abel D] [Measured D] [Tensor D]
namespace Camera.Harbor
variable {a : Camera U Λ H} {Z : D} (p : a.Harbor Z)
variable [U.CI] [LengthComplete D] [Axial S] [EnergyTheory.{0}] [LimAPI.{0,0,0}]
variable {c : Col}

variable {t : Angle M U w} {x : w.channel → ℝ}
variable {b : a.latticeCosts w c} {d : Studio.cut Z w c → EReal}
variable {u v r : a.cord w c}

open scoped NNReal
open Damages

omit [U.CI] [Axial S] [EnergyTheory] [LimAPI] in
private lemma signal_eq (t : Angle M U w) (x : w.channel → ℝ) (i) :
    a.aim t.beam (probe 0 x) i = M.square (a.send t.toDrift x i) :=
  M.focus_probe _ x

variable {p}

lemma Flash.sold (s : Song t x b) (h : p.Flash u) :
    Tendsto (fun i => sheetCost b i (u i)) U.f
      (𝓝 ↑((p.film t c).deg (p.q u) (probe 0 x))) := by
  refine ((continuous_coe_real_ereal.tendsto _).comp (h.price t (probe 0 x))).congr fun i => ?_
  simp only [Function.comp_apply,Camera.price,signal_eq]
  exact ((a.lit s i).sold (a.good w c i) (h.sound i)).symm

variable (p)

omit [U.CI] [LengthComplete D] [Axial S] [EnergyTheory] [LimAPI] in
private lemma bonus (u v r : a.cord w c) (m : ℝ≥0) :
    Tendsto (fun i => (jaws (u i) (v i) m).bonus (r i)) U.f
      (𝓝 ((jaws (p.q u) (p.q v) m).bonus (p.q r))) := by
  simp only [jaws,CutTilt.bonus_cons,CutTilt.bonus_nil,add_zero,← p.q_inf]
  exact ((p.rank _).const_mul _).add ((p.rank _).const_mul _)

private lemma beat (s : Song t x b)
    (hu : p.Flash u) (hv : p.Flash v) (hr : a.Sound r)
    {k} (hk : a.SplitUp k) (e : p.q k = p.q r) {d₀ : ℝ}
    (low : Tendsto (fun i => sheetCost b i (k i)) U.f (𝓝 (d₀ : EReal)))
    (m : ℝ≥0) (z : ℝ) :
    d₀ ≤ p.ticket t (probe 0 x) (p.q u) (p.q v) m z -
      ((jaws (p.q u) (p.q v) m).bonus (p.q r) - (z+m) * rk (p.q r)) := by
  let y := (p.film t c).deg (p.q u) (probe 0 x) + (p.film t c).deg (p.q v) (probe 0 x)
  rw [← e]
  refine affordable (a := M.a) (m := m) (p := z+m) (r := y)
    (z := (Fintype.card c.pos : ℝ)) fun B T hb ht => ?_
  have hbud := moves (a := M.a) (m := m) (p := z+m) (z := (Fintype.card c.pos : ℝ))
    (B := B) (T := T) (a.tension t.follows c x) (a.due t.follows c x x)
    ((hu.price t (probe 0 x)).add (hv.price t (probe 0 x)))
  have hdis := ((p.eq_iff k r).mp e).const_mul (Batch.discount M.a B T m (z+m))
  rw [mul_zero] at hdis
  have call := p.ticket_limit t (probe_mem 0 x) hu.reg hv.reg m z
  have g := ((call.sub ((p.bonus u v k m).sub ((p.rank k).const_mul (z+m)))).add hdis).add hbud
  rw [add_zero] at g
  apply EReal.coe_le_coe_iff.mp
  refine le_of_tendsto_of_tendsto low ((continuous_coe_real_ereal.tendsto _).comp g)
    (Eventually.of_forall fun i => ?_)
  simp only [Function.comp_apply,Camera.price,signal_eq,← a.size w c i]
  exact (a.lit s i).claim (a.good w c i) (a.thick w c i) a.stove.pin a.stove.cmp
    (hu.sound i) (hv.sound i) (hk i) (hr i) hb ht m (z+m)

variable {p}

lemma Listening.constrain (s : Song t x b) (h : p.Listening b d)
    (hr : a.Sound r)
    {K L} (hk : p.reg w c K) (hl : p.reg w c L) (box : p.q r ∈ Set.Icc K L)
    (z y : ℝ)
    (cap : ∀ B ∈ Set.Icc K L, p.reg w c B →
      (p.film t c).deg B (probe 0 x) - z * rk B ≤ y) :
    d (p.q r) ≤ ↑(y + z * rk (p.q r)) := by
  by_cases g : d (p.q r) = ⊥
  · rw [g]; exact bot_le
  have e := EReal.coe_toReal ((h.nonpos s _).trans_lt (by simp)).ne g
  obtain ⟨k,qk,sk,low⟩ := h.attain_stable s hr.stable g
  rw [← e] at low ⊢
  obtain ⟨u,rfl,hu⟩ := p.flash hk
  obtain ⟨v,rfl,hv⟩ := p.flash hl
  refine EReal.coe_le_coe_iff.mpr (le_of_forall_pos_le_add fun ε he => ?_)
  obtain ⟨m,f⟩ := p.ticket_anchor t (probe_mem 0 x) hk hl (box.1.trans box.2) cap he
  have j := p.beat s hu hv hr sk qk low m z
  simp only [jaws,CutTilt.bonus_cons,CutTilt.bonus_nil,inf_eq_right.mpr box.1,
    inf_eq_left.mpr box.2] at j
  linear_combination f + j

lemma Listening.realize (s : Song t x b) (h : p.Listening b d)
    {K} (hk : p.reg w c K) : d K = (p.film t c).deg K (probe 0 x) := by
  obtain ⟨u,rfl,f⟩ := p.flash hk
  apply le_antisymm
  · simpa using h.constrain s f.sound hk hk ⟨le_rfl,le_rfl⟩ 0
      ((p.film t c).deg (p.q u) (probe 0 x)) (by simp)
  · obtain ⟨_,l,k⟩ := h.upper u
    exact (tendsto_nhds_unique (f.sold s) k).le.trans l

end Camera.Harbor

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
