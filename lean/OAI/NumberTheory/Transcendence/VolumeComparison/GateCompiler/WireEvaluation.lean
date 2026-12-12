module

public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.CommonInputs
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Accounting
import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Act
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.LatticeEquivalence

/-!
# Cable semantics

1. A syntax stage yields a statement about the actual pulse presentation.
2. A station is a stage with additional metric bounds for using
   a cable itself as spectator.

Credits as in `MetricVelocity`, `Base`, `Meter`. As in the earlier Schanuel proofs
`Presentation.TensorBound.Voice`, `Pairing.ExprApprox` for playing products of wires.
Uses `OperatorBounds.Groove` on transports up to tracking.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit PeriodBounds Filter Topology

variable {ι : Type} {X Y : Reg ι}

namespace EvaluationScale

variable [OperatorBounds] {C : PriceSystem ι} {d : EvaluationScale ι} {n : ℕ}

lemma crew.limitCost (hw : d.crew n X) (t : d.Trial C) :
    Crew C.step C.U d.k d.R n X :=
  t.step.symm ▸ hw.narrow t.ultra

lemma crew.hasRate (hw : d.crew n X) (t : d.Trial C) :
    (X.safe C.mood).HasRate (X.safe C.mood).rate :=
  Safe.hasRate_of_bound _ (hw.limitCost t)

lemma crew.rate_le (hw : d.crew n X) (t : d.Trial C) :
    (X.safe C.mood).rate ≤ n * (d.R / d.k)^2 :=
  le_of_tendsto (hw.hasRate t) (hw.limitCost t)

lemma crew.warm (hw : d.crew n X) (t : d.Trial C) (hp : Powered d.L X) :
    (X.safe C.mood).Warm :=
  (hw.hasRate t).warm_pow t.allows hp

variable {b : Cable X} {c : Cable Y}

omit [OperatorBounds] in
lemma Stage.of_tensor (h : d.Stage n (b.tensor c)) : d.Stage n b ∧ d.Stage n c :=
  ⟨⟨h.crew.fst, h.format.1, ((le_max_left ..).trans (Nat.le_succ _)).trans h.depth⟩,
    ⟨h.crew.snd, h.format.2, ((le_max_right ..).trans (Nat.le_succ _)).trans h.depth⟩⟩

omit [OperatorBounds] in
lemma Stage.of_perm {e : ∀ i, X i ≃ Y i} (h : d.Stage n (b.perm e)) :
    d.Stage n b :=
  ⟨h.crew.perm (fun i => (e i).symm), h.format, (Nat.le_succ _).trans h.depth⟩

lemma Stage.pp_pulse (h : d.Stage n b) (t : d.Trial C) (i : ι) :
    (h.pulse C.mood t.step).scroll.pp i = (Gen.pulse (b.layout d.step i)).pp := rfl

lemma Stage.lat_pulse (h : d.Stage n b) (t : d.Trial C) :
    (h.pulse C.mood t.step).scroll.lat C = (b.eval C).val := by
  symm
  induction b with
  | O X =>
    rw [Cable.eval]
    change (Scroll.origin C.mood X).lat C = _
    refine congrArg (Scroll.lat C) (Scroll.ext fun i => ?_)
    rw [h.pp_pulse t, Cable.layout, ← Gen.wire_pulse]
    rfl
  | wire X p =>
    have hp : ∀ᶠ i in C.U, |p i| ≤ n * d.k := .of_forall h.format.2
    erw [Cable.eval, t.flagTemplateLaws.val_oneTap (h.crew.warm t h.format.1)
      (tendsto_score hp) ⟨_, hp⟩, FlagTests.Track.lat_wire]
    refine congrArg (Scroll.lat C) (Scroll.ext fun i => ?_)
    rw [h.pp_pulse t, Cable.layout, ← Gen.wire_pulse, ← t.step, mul_comm (C.step i)]
    rfl
  | tensor b c ih jh =>
    rw [Cable.eval]
    obtain ⟨hb,hc⟩ := h.of_tensor
    obtain ⟨r,_,pp,e⟩ := Hall.pack_scroll _ _ (hb.good_pulse _ _)
      (hc.good_pulse _ _) (ih hb) (jh hc)
    refine e.trans (Scroll.lat_eq_track C (.of_forall fun i => ?_))
    rw [pp, hb.pp_pulse t, hc.pp_pulse t, h.pp_pulse t, Cable.layout, ← Gen.pulse_prod]
    exact PP.track_gens ..
  | perm e x ih =>
    rw [Cable.eval, Hall.val_run, ih h.of_perm]
    refine Twist.move_perm_track C (.of_forall fun i => ?_)
    rw [h.of_perm.pp_pulse t, h.pp_pulse t, Cable.layout]
    exact (PP.track_pulse (e i).symm (Tensor.Layout.local_comap _ _)).symm

/-- Radius squared for a template, prescribed as a function of
the ultrafilter. -/
def flagCost (d : EvaluationScale ι) (X : Reg ι) (U : Ultrafilter ι) (s r : ℝ) : ℝ :=
  (limUnder U (fun i => (d.step i)^2 * Real.log (Fintype.card (X i)))) / 2 *
    (s^2 + r^2)

/-- Generous budget multiplier for a single template. -/
def heat (n : ℕ) := n * (n+1)

omit [OperatorBounds] in
lemma le_heat (n) : n ≤ heat n :=
  Nat.le_mul_of_pos_right n (Nat.succ_pos n)

lemma Trial.flagCost_eq (t : d.Trial C) (X : Reg ι) (s r : ℝ) :
    d.flagCost X C.U s r = (X.safe C.mood).rate / 2 * (s^2 + r^2) := by
  rw [flagCost, ← t.step]
  rfl

lemma Trial.flagCost_le (t : d.Trial C) (hw : d.crew n X)
    {s r : ℝ} (hs : |s| ≤ n*d.k) (hr : |r| ≤ n*d.k) :
    d.flagCost X C.U s r ≤ ((heat n) * d.R)^2 := by
  rw [t.flagCost_eq]
  have hk := d.hk
  have h : (X.safe C.mood).rate ≤ ((n:ℝ)+1)^2 * (d.R / d.k)^2 :=
    (hw.rate_le t).trans (mul_le_mul_of_nonneg_right
      (by nlinarith only [Nat.cast_nonneg (α := ℝ) n]) (sq_nonneg _))
  refine (mul_le_mul (div_le_div_of_nonneg_right h (by norm_num))
    (add_le_add (sq_le_sq.mpr (hs.trans (le_abs_self _)))
      (sq_le_sq.mpr (hr.trans (le_abs_self _))))
    (by positivity) (by positivity)).trans_eq ?_
  unfold heat
  push_cast
  field_simp
  ring

lemma Trial.meter_flag (t : d.Trial C) (hw : d.crew n X) (hp : Powered d.L X)
    (a : ∀ i, AddCommGroup (X i))
    {s r : ℝ} (hs : |s| ≤ n*d.k) (hr : |r| ≤ n*d.k) :
    Meter (C.flag (X.safe C.mood) a s r)
      (d.flagCost X C.U s r) (heat n * d.R) := by
  have h : dist (C.flag (X.safe C.mood) a s r) (hallO C _) ^ 2 = d.flagCost X C.U s r := by
    rw [← t.flagTemplateLaws.flag_zero _ a, t.flagTemplateLaws.dist_flag_sq (hw.warm t hp),
      sub_zero, sub_zero, t.flagCost_eq]
  exact ⟨t.flagTemplateLaws.balanced_flag .., h, le_of_sq_le_sq
    (h.trans_le (t.flagCost_le hw hs hr)) (mul_nonneg (Nat.cast_nonneg _) d.hR.le)⟩

/-- Cable on stage, also with prescribed radius within the same budget. -/
structure Station (d : EvaluationScale ι) (n : ℕ) (b : Cable X) : Prop where
  stage : d.Stage n b
  cost : ∃ r : Ultrafilter ι → ℝ,
    ∀ C : PriceSystem ι, d.Trial C → Meter (b.eval C) (r C.U) (n * d.R)

variable {m : ℕ}

omit [OperatorBounds] in
lemma pay_mono (d : EvaluationScale ι) (l : n ≤ m) : (n:ℝ) * d.R ≤ m * d.R :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast l) d.hR.le

lemma Station.mono (h : d.Station n b) (l : n ≤ m) : d.Station m b :=
  let ⟨r,hr⟩ := h.cost
  ⟨h.stage.mono l, r, fun _ t => (hr _ t).mono (d.pay_mono l)⟩

lemma Station.O (h : d.crew n X) : d.Station n (.O X) := by
  refine ⟨.O h, fun _ => 0, fun _ _ => ?_⟩
  rw [Cable.eval]
  exact (Meter.base _).mono (mul_nonneg (Nat.cast_nonneg _) d.hR.le)

lemma Station.tensor (h : d.Station n b) (k : d.Station m c) :
    d.Station (n+m+1) (b.tensor c) := by
  obtain ⟨r,hr⟩ := h.cost
  obtain ⟨s,hs⟩ := k.cost
  refine ⟨h.stage.tensor k.stage, fun u => r u + s u, fun _ t => ?_⟩
  rw [Cable.eval]
  refine ((hr _ t).pack (hs _ t)).mono ?_
  rw [← add_mul, ← Nat.cast_add]; exact d.pay_mono (Nat.le_succ _)

lemma Station.perm (h : d.Station n b) (e : ∀ i, X i ≃ Y i) :
    d.Station (n+1) (b.perm e) := by
  obtain ⟨r,hr⟩ := h.cost
  refine ⟨h.stage.perm e, r, fun _ t => ?_⟩
  rw [Cable.eval]
  exact ((hr _ t).ride _ (AdmissibleGate.run_perm_hallO ..)).mono (d.pay_mono (Nat.le_succ _))

lemma Station.wire (hw : d.crew n X) (hp : Powered d.L X)
    {p : ι → ℝ} (h : ∀ i, |p i| ≤ n*d.k) :
    d.Station (heat n) (.wire X p) := by
  refine ⟨Stage.mono ⟨hw, ⟨hp, h⟩, Nat.zero_le _⟩ (le_heat n),
    fun u => d.flagCost X u (limUnder u p) (limUnder u p), fun C t => ?_⟩
  have h₀ := lim_score (U := C.U) (.of_forall h)
  rw [Cable.eval, ← C.flag_diag _ (fun _ => FlagTests.someAdd _)]
  exact t.meter_flag hw hp _ h₀ h₀

end EvaluationScale
end OAI.NumberTheory.Transcendence.VolumeComparison
