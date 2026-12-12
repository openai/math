module

public import OAI.NumberTheory.Transcendence.Mobile.Scales
import OAI.NumberTheory.Transcendence.Arith.Scl

/-! # The three local collapse steps

We start with a machine for a unit specialization of the source. The
de Rham vectors are also assumed reasonably small. There is a trail
(with controlled rank and precision costs) to a down gate:

* Bridge: exact gauge change, then perturb.
* Terminal: remark exactly, localize, invoke the terminal criterion.
* Archimedean: remark exactly, localize, nudge via clock gauge, undo
  the localization, and perturb samples.

No boundedness of any intermediate machine is needed.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)
open Arith

variable {e : Layout} {w w' : e.WorldData} {z z' : e.SampleData}
  {G : Strategy e.setup} {t r : ℝ} {K : Type} [NormedField K] [CharZero K]

def LostAll (G : Strategy e.setup) (w : e.WorldData) (z : e.SampleData) (t r : ℝ) : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (σ : qbar →+* K) u y ctl, Down G t r (load w z σ u y ctl).full

def LocalStep (G : Strategy e.setup) (w : e.WorldData) (z : e.SampleData)
    (t r : ℝ) (σ : qbar →+* K) : Prop :=
  ∀ {u y}, UnitBound u → UnitBound y →
    (∀ i, VecSmall (e.k * e.ℓ) (z.atPlace σ y i)) →
    ∀ ctl, Trail G t r (4*e.dust) (e.stepPrec w.H / 2) (load w z σ u y ctl)

variable [Big e]

lemma one_le_quota (e : Layout) [Big e] : 1 ≤ e.quota := by scl unfold [quota] only [e.ellScale]

lemma charge_floor (hw : w.Valid) : e.quota ≤ w.H := e.quota_le_goodPrec.trans hw.H_ge

lemma precision_room (hw : w.Valid) : 100 * e.quota ≤ e.stepPrec w.H := by
  scl unfold [Config.stepPrec] only [e.large, e.quota_pos, charge_floor hw]

lemma prec_nonneg (hw : w.Valid) : 0 ≤ e.stepPrec w.H := by
  linarith [precision_room hw, e.quota_pos]

lemma bridge_step (hw : w.Valid)
    {σ : qbar →+* K} (h : Bridge w w' z z' σ) (hl : LostAll G w' z' t r) :
    LocalStep G w z t r σ := by
  intro u y hu hy hb ctl
  obtain ⟨τ,D,g,⟨hD,ho,p,hh,hm⟩,hlabel,hs⟩ := h
  obtain ⟨u',hm⟩ := hm _ hu
  obtain ⟨y',hs⟩ := hs _ hy
  let n := (load w z σ u y ctl).cross w' p D g
  have hnb (i) : VecSmall e.cap (n.η i) := ((hb i).gsmul (hD false)).mono
    (by scl unfold [cap] only [e.ellScale, e.s_le_ell, e.log_cardB])
  have happrox : Machine.Approx e.dust (e.stepPrec w.H - 2*e.quota) n
      (load w' z' τ u' y' n.ctl) := by
    refine Machine.approx (funext hlabel).symm rfl rfl rfl ?_ hnb hs e.cap_pos.le
      (prec_nonneg hw) (by linarith only [e.shift_le, e.quota_pos])
    intro v i
    exact near_pushMove (hm v i) (hD v) e.ell_pos.le (by
      linarith only [e.toll_to_quota e.ell_le_cap, e.move_bits.trans e.bits_le_quota])
  obtain ⟨_,ha,he⟩ := cross_op hh ho z σ u y ctl
  have ht := (hl τ u' y' n.ctl).trail_after happrox
  refine (ht.align he ?_ e.ell_pos.le ?_).mono (by linarith only [e.dust_nonneg]) le_rfl
  · exact fun v => Gauge.Tame.of_linear (fun _ => D v) (fun _ => hD v) (ha v)
  · linarith only [e.dye_le e.ell_le_cap, precision_room hw, e.quota_pos]

variable {σ : GQ} {g : GL e.B e.Z}

def marked (z : e.SampleData) (σ : GQ) (g : GL e.B e.Z) (y : z.Param → ℂ) : e.Tray :=
  ⟨fun i => g.val *ᵥ z.label i, z.atPlace (conjHom σ) y⟩

/-- Remark exactly, then enter the localization. -/
lemma via_local (hw : w.Valid) (hl : w.Localizes) (hr : w.Remarks σ g)
    (cont : ∀ y, UnitBound y →
      let v := marked z σ g y
      (∀ i, VecSmall (e.k * e.ℓ) (v.η i)) →
      ∀ ctl u (f : Net w e.frameBound),
      (∀ v' : e.Tray, Machine.Approx e.dust (e.stepPrec w.H) (v'.actual w ctl u) (v'.localized f ctl)) →
      Trail G t r (3*e.dust) (e.stepPrec w.H - 5*e.quota) (v.localized f ctl)) :
    LocalStep G w z t r (conjHom σ) := by
  intro u y hu hy hb ctl
  obtain ⟨u',_,hu',ha,he⟩ := remark_op hr z hu y ctl
  have hloc : w.LocalAt u' e.frameBound (e.stepPrec w.H) := hl _ hu'
  obtain ⟨f,hf⟩ := Tray.find_net hw (by scl unfold [Config.frameBound] only [e.large]) hloc
  have ht := cont y hy hb ctl u' f (fun v => hf v ctl)
  have ht' : Trail G t r (4*e.dust) (e.stepPrec w.H - 6*e.quota)
      (remarked w z σ g u' y ctl) := by
    refine ht.approx (hf (marked z σ g y) ctl) ?_ ?_ ?_ <;> linarith only [e.one_le_quota]
  refine ht'.align he (a := 0) ?_ le_rfl ?_
  · intro b
    exact Gauge.Tame.of_linear (fun _ => 1) (fun _ => GLBound.one) (fun s => by simp [ha])
  · linarith only [e.dye_le e.cap_pos.le, precision_room hw, e.quota_pos]

lemma terminal_step (hw : w.Valid) (hl : w.Localizes) (hr : w.Remarks σ g)
    (h : Terminal z (w.P false) σ g) (ht : t ≤ 1) (hbudget : r ≤ e.setup.budget) :
    LocalStep G w z t r (conjHom σ) := by
  apply via_local hw hl hr
  intro y hy v _ ctl _ f _
  obtain ⟨x,_,_,hx,hb,hg,hv,hc⟩ := h y hy
  have hd := down_terminal G (v.localized_local f ctl) ⟨x,hx,hb⟩ hg hv hc ht hbudget
  exact hd.trail_after (fun _ => (Near.refl _ _).mono (by linarith only [e.dust_nonneg]) le_rfl)

private lemma nudge_bound (hw : w.Valid) {v : e.Tray} (hv : ∀ i, VecSmall (e.k * e.ℓ) (v.η i))
    {d} (hd : ∀ i, VecSmall (-100 * e.frameBound) (frac e.n (d i))) (i) :
    VecSmall e.cap ((v.nudge (w.P false) d).η i) := by
  refine ((hv i).sub ((hd i).gsmul (hw.P_bound false))).mono ?_
  scl unfold [cap, Config.frameBound] only [e.ellScale, e.log_cardB, e.s_le_ell]

lemma arch_step (hw : w.Valid) (hl : w.Localizes) (hr : w.Remarks σ g)
    (h : Tiny z z' (w.P false) w.H σ g) (hlost : LostAll G w z' t r) :
    LocalStep G w z t r (conjHom σ) := by
  apply via_local hw hl hr
  intro y hy v hv ctl u f hf
  obtain ⟨y',d,hlabel,hd,heta⟩ := h y hy
  have hb (i) : VecSmall (-100 * e.frameBound) (frac e.n (d i)) :=
    fun j => (hd i j).trans (by scl unfold [Config.tiny, Config.frameBound] only [e.large])
  let v' := v.nudge (w.P false) d
  have ht1 : Trail G t r e.dust (e.stepPrec w.H - e.quota) (v'.actual w ctl u) := by
    apply (hlost refHom u y' ctl).trail_after
    refine Machine.approx (funext hlabel) rfl rfl rfl ?_ (nudge_bound hw hv hb) heta
      e.cap_pos.le (prec_nonneg hw) (by linarith only [e.shift_le])
    exact fun _ _ => (Near.refl _ _).mono
      (by unfold Config.moveRank Config.rankRatio; positivity) le_rfl
  have ht2 : Trail G t r (2*e.dust) (e.stepPrec w.H - 2*e.quota) (v'.localized f ctl) := by
    refine ht1.approx (hf v').symm ?_ ?_ ?_ <;> linarith only [e.one_le_quota]
  obtain ⟨_,hg,he⟩ := v.localized_nudge f ctl hb (by scl unfold [Config.frameBound] only [e.large])
  refine ht2.wear hg le_rfl he ?_ ?_
  · exact le_of_eq (by ring)
  · linarith only [e.dye_le e.cap_pos.le, e.one_le_quota]

end OAI.NumberTheory.Transcendence.Mobile.Layout
