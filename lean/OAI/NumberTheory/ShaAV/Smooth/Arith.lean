module

public import OAI.NumberTheory.ShaAV.Smooth.VelocityArc
public import OAI.NumberTheory.ShaAV.Smooth.SystemInf
public import OAI.NumberTheory.ShaAV.Smooth.SystemArith
public import OAI.NumberTheory.ShaAV.Inf.Action

/-!
# Conjugation of parameter arcs
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SAV.AV.Params

open OAI.NumberTheory.ShaFiniteness

variable {X : AV} {p : X.Params} {g : AutC} {K : Amb} {x : X}

lemma Stable.evalInf_act {σ : Type*} (hp : p.Stable g) (hX : X.Stable g)
    (ξ : X.Arc σ) (a : Fin X.g) :
    p.evalInf (ξ.act g) a =
      MvPowerSeries.map (g : ℂ →+* ℂ) (p.evalInf ξ a) := by
  simp only [evalInf, map_sum, map_mul, PV.Inf.map_series_algebraMap, hp _ _,
    ξ.act_aff hX.toStable]

lemma IsArc.act {ξ : X.Arc (Fin X.g)} (h : p.IsArc x ξ) (hX : X.Stable g)
    (hp : p.Stable g) :
    p.IsArc (X.act g x) (ξ.act g) := by
  refine ⟨by rw [ξ.act_base hX.toStable, h.1], fun a => ?_⟩
  rw [hp.evalInf_act hX, h.2, hp.eval_act hX]
  simp

lemma Defined.eval_mem (hp : p.Defined K) (hx : X.Rat K x) (a : Fin X.g) :
    p.eval x a ∈ K :=
  K.sum_mem fun j _ => K.mul_mem (hp a j) (K.div_mem (hx j) (hx _))

lemma Defined.evalInf_mem {σ : Type*} {ξ : X.Arc σ} (hp : p.Defined K)
    (hξ : ξ.Rat K) (a : Fin X.g) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (p.evalInf ξ a) ∈ K := by
  simp [evalInf, MvPowerSeries.algebraMap_apply]
  exact K.sum_mem fun j _ => K.mul_mem (hp a j) (hξ.aff _ j d)

variable [SmoothKit]

lemma Reg.act (hx : p.Reg x) (hX : X.Stable g) (hp : p.Stable g) :
    p.Reg (X.act g x) := by
  apply ((p.isArc_arc hx).act hX hp).reg
  rw [hX.coord_act]
  exact (map_ne_zero g).mpr hx.1

lemma Stable.act_arc (hp : p.Stable g) (hX : X.Stable g) (hx : p.Reg x) :
    (p.arc x).act g = p.arc (X.act g x) :=
  ((p.isArc_arc hx).act hX hp).eq_arc (hx.act hX hp)

lemma Defined.rat_arc (hp : p.Defined K) (hX : X.Defined K) (hx : X.Rat K x)
    (hr : p.Reg x) :
    (p.arc x).Rat K := by
  rw [PV.Inf.rat_iff hX.pv]
  intro g hg
  rw [(hp.stable hg).act_arc (hX hg) hr, hx.act hg]

lemma Defined.rat_arc_zero (hp : p.Defined K) (hX : X.Defined K) :
    (p.arc 0).Rat K :=
  hp.rat_arc hX hX.rat_zero p.reg_zero

end SAV.AV.Params
