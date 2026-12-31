module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Current
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Force
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.Price.Rank

/-!
# Sending the starting signal
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

variable [Probe.PricingAPI]
  {d : ℕ} {m : Meter} {w : Watch}
  {X Y : Berth} {s : Sonar d Y.dial}
  {C : Cable d X.dial Y.dial}
  {P : Y.dial.C ⟶ Y.dial.C}
  {R : Stand Y.dial} {L : ℝ}
  {S : X.slot.Act ⥤ Y.slot.Act}

omit [Probe.PricingAPI] in
lemma Gate.Tiny.on {Y : Dial} {g : Gate Y} {R : Stand Y} {η : ℝ}
    (tiny : g.Tiny R η) (hn : 0 ≤ η) {a : Y.C.Obj} {h : ℝ} (ha : R.Carries a h) :
    g.fee a ≤ η*h := by
  obtain ⟨_,⟨i⟩,_,l,r⟩ := ha
  rw [Gate.fee_iso i]
  exact (tiny r).trans (mul_le_mul_of_nonneg_left l hn)

def Cable.debt (C : Cable d X.dial Y.dial) (f : ℝ) (v : X.slot.Act) : ℝ :=
  C.r * miss (X.dial.price I) f (C.α.app (X.enter.obj v))

namespace Cable

lemma Live.debt_nonneg (live : C.Live s m) (f v) :
    0 ≤ C.debt f v :=
  mul_nonneg live.pos.le (sub_nonneg.mpr (Price.rk_le_target ..))


lemma Live.sound (live : C.Live s m)
    (tp : X.TruePrice)
    (wf : w.Fits m) (cf : C.Fits w)
    {p f : ℝ} {v : X.slot.Act} (near : Near X.slot p v)
    (hf : activeFloor p f) :
    Sounding s w C.t C.y (C.β (X.enter.obj v)) p f
      (C.debt f v / C.r) (2 * (X.slot.P I).mass v / C.r) := by
  obtain ⟨r,hr,lo,hi⟩ := near
  have low := (tp I).ge_iff.mpr lo
  have high := (tp I).low hi
  refine ⟨by exact_mod_cast live.ty, cf.2,hf,?_,?_,?_,?_⟩
  · intro u hu
    have dr := live.static u (wf cf.1 hu) (X.enter.obj v)
    exact ⟨fun _ h => dr.lower low (by linarith),
      (s.base.sound d I).low_mono (dr.upper high) (by linarith)⟩
  · intro u hu
    have dr := live.static u (wf cf.1 hu) (X.enter.obj v)
    rw [le_div_iff₀' live.pos]
    refine dr.mass.trans ?_
    rw [(tp I).mass]
    exact mul_le_mul_of_nonneg_right (by norm_num) ((X.slot.P I).mass_nonneg v)
  · intro u _ uy
    exact fun _ h => live.source u uy _ _ low (by linarith)
  · rw [live.alpha, le_div_iff₀' live.pos]
    exact le_rfl


omit [Probe.PricingAPI] in
private lemma account {r x k c K e err τ L m : ℝ}
    (pr : 0 < r)
    (h : r⁻¹ * x ≤ c * (e/r + τ * (2*m/r) + τ*(L*m)/r))
    (bd : e ≤ k * err)
    (hc : 0 ≤ c) (hk : c*k ≤ K) (pay : 3*c ≤ K)
    (hl : 1 ≤ L) (pt : 0 ≤ τ) (pm : 0 ≤ m) (pe : 0 ≤ err) :
    x ≤ K * err + τ * (K * L * m) := by
  rw [← mul_div_assoc, ← add_div, ← add_div, ← mul_div_assoc,
    ← div_eq_inv_mul, div_le_div_iff_of_pos_right pr] at h
  have pl : 0 ≤ L := by linarith
  calc
    _ ≤ _ := h
    _ = c*e + τ*(c*(2+L) * m) := by ring
    _ ≤ c*(k*err) + τ*(c*(3*L) * m) := by
      gcongr
      linarith
    _ = c*k*err + τ*(3*c*L * m) := by ring
    _ ≤ _ := by gcongr

lemma Live.passes (live : C.Live s m)
    (tp : X.TruePrice)
    (sound : s.TruePrice)
    (wf : w.Fits m) (cf : C.Fits w)
    (seat : C.Seat S P R L)
    {k c K : ℝ} (pc : 0 ≤ c) (pk : c*k ≤ K) (pay : 3*c ≤ K)
    (pl : 1 ≤ L)
    (force : Force d w C.t c)
    {err : ℝ → X.slot.Act → ℝ}
    (pe : ∀ f v, 0 ≤ err f v)
    (bd : ∀ f v, C.debt f v ≤ k * err f v) :

    Passes S err (Y.tests (w.spot d C.t) R) K (K*L) := by
  intro v p near f hf
  refine ⟨pe f v,?_⟩
  rintro τ g pt ⟨gate,fits,tiny,rfl⟩
  have cost := force sound (live.sound tp wf cf near hf)
    pt (fits.pull (seat.shows _)) (a := τ * (L * (X.slot.P I).mass v)/C.r) (by
      intro u hu
      rw [Gate.pull_fee live.pos, ← div_eq_inv_mul, div_le_div_iff_of_pos_right live.pos]
      exact tiny.on pt (seat.carries u hu v))
  rw [Gate.pull_fee live.pos] at cost
  rw [Function.comp_apply, Gate.fee_iso (seat.obj v).some]
  exact account live.pos cost (bd f v) pc pk pay pl pt ((X.slot.P I).mass_nonneg v) (pe f v)

end Cable

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
