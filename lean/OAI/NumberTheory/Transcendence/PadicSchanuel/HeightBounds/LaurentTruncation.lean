module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds.Certificates
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.SimultaneousMarkings
public import OAI.NumberTheory.Transcendence.PadicSchanuel.TorusPaths.PermutationRepresentations
import OAI.NumberTheory.Transcendence.PadicSchanuel.GrowthScale.PowerBounds

/-!
# Laurent truncations with simultaneous height bounds

Choose a common truncation threshold for the operators. The resulting Laurent
polynomials satisfy both the adelic height bounds and the local approximation bounds.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds.FourierTruncation

open OAI.NumberTheory.Transcendence.Schanuel Calibration Filter Places OAI.NumberTheory.Transcendence.Schanuel.Calibration MetricComparison

/-- A promised tape budget as a function of mode width D.
Compare `HeightBounds.riderCost` per mode at the scalar seam. -/
@[expose] public def quota (k K : ℝ) (D : ℕ) : ℝ :=
  K + 1000 * k^2 * D

variable {p : ℕ} [Fact p.Prime]

section
variable (j : CalibrationProblem p)

private def capAt (m : ℕ) : ℝ := cap (j.plan.K m) j.d.a
private def cut (m b : ℕ) : ℝ := capAt j m / j.plan.t m b
private def slope (arc : Bool) (m : ℕ) : ℝ := gamma (j.plan.K m) j.d.a arc

private lemma cap_pos (m) : 0 < capAt j m := j.d.clock.kpow_pos m _

private lemma cut_pos (m b) : 0 < cut j m b := div_pos (cap_pos j m) (j.plan.t_pos ..)

private lemma cap_le (m) : capAt j m ≤ j.plan.K m :=
  calc
    _ ≤ (j.plan.K m) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (j.plan.one_lt_K m).le
      (by linarith only [j.d.a_lt])
    _ = _ := Real.rpow_one _

private lemma cap_rate : j.d.clock.Rate (capAt j) (j.d.a / 10000) :=
  j.d.clock.kpow_rate _

private lemma cap_grows : Tendsto (capAt j) j.plan.U atTop :=
  j.d.clock.kpow_grows (div_pos j.d.a_pos (by norm_num))

private lemma slope_rate (arc) :
    j.d.clock.Rate (slope j arc) (if arc then -j.d.a/1000 else -1+60*j.d.a) :=
  j.d.clock.kpow_rate _

private lemma fee_cut (arc) {ε} (hε : 0 < ε) :
    ∀ᶠ m in j.plan.U, ∀ b, capAt j m * (slope j arc m * cut j m b) ≤ j.fee arc ε m b := by
  have base := (cap_rate j).mul ((slope_rate j arc).mul (cap_rate j))
  have εrate := (j.d.clock.hasPowerOrder_const hε).hi
  cases arc with
  | true =>
    filter_upwards [base.vs εrate (by simp; linarith only [j.d.a_pos])] with m hm
    intro b
    rw [cut, ← mul_div_assoc, ← mul_div_assoc, CalibrationProblem.fee, CalibrationProblem.arc]
    exact div_le_div_of_nonneg_right hm.le (j.plan.t_pos m b).le
  | false =>
    have mf : j.d.clock.PowerLowerBound j.massFloor (1000*j.d.a - 1) := j.d.clock.rpow_powerLowerBound _
    have hr : j.d.clock.Rate j.plan.h j.d.a :=
      (j.d.clock.kpow_rate _).congr (.of_forall fun m => (j.plan_h m).symm)
    filter_upwards [(base.mul hr).vs (εrate.mul mf) (by simp; linarith only [j.d.a_pos])] with m hm
    intro b
    rw [cut, ← mul_div_assoc, ← mul_div_assoc, CalibrationProblem.fee, CalibrationProblem.common, CalibrationProblem.T, mul_comm (j.plan.t m b),
      ← div_div]
    exact div_le_div_of_nonneg_right ((le_div_iff₀ (j.plan.h_pos _)).mpr hm.le) (j.plan.t_pos m b).le

private lemma cheap_quota (K : ℕ → ℝ) {w : TorusPaths.WidthProfile} (hw : w.ScaleBounded j) :
    j.plan.Cheap (fun m b => capAt j m * quota (j.plan.K m) (K m) (w.width m b)) := by
  simp only [quota, mul_add]
  refine Plan.Cheap.add (.constCloud _) ?_
  refine ⟨2000, ?_⟩
  filter_upwards [hw] with m hm
  filter_upwards [hm] with b hb
  have hk := j.plan.K_pos m
  have hk1 := (j.plan.one_lt_K m).le
  have hh := (j.plan.one_lt_h m).le
  have hc : capAt j m ≤ j.plan.K m ^ 2 :=
    (cap_le j m).trans (le_self_pow₀ hk1 (by decide))
  have ht := j.plan.t_pos m b
  calc
    _ = capAt j m * (1000 * j.plan.K m ^ 2 * (j.plan.t m b * w.width m b)) := by ring
    _ ≤ j.plan.K m ^ 2 * (1000 * j.plan.K m ^ 2 * (2 / j.plan.K m ^ 5)) := by gcongr
    _ = 2000 * 1 / j.plan.K m := by field_simp; ring
    _ ≤ 2000 * j.plan.h m ^ 3 / j.plan.K m := by gcongr; exact one_le_pow₀ hh

private lemma quota_nonneg {k K : ℝ} (h : 0 ≤ K) {D} : 0 ≤ quota k K D := by
  unfold quota; positivity

private lemma fee_mono {arc test : Bool} (hst : arc ≤ test) {ε} (hε : 0 ≤ ε) (m b) :
    j.fee arc ε m b ≤ j.fee test ε m b := by
  cases arc
  · exact j.common_le_fee _ hε m b
  · cases test
    · contradiction
    · exact le_rfl

/-!
A single clip delivers special and aggregate bounds.
Special bounds apply to good shots. Part of the advantage is their Envelope
is tighter at matching places: at a finite place it lets us take r=0, so we can
afford the cutoff even when there is a stricter local target.
Aggregate bills use the budget of the simultaneous marking and all Envelopes.
-/

private def site (m b : ℕ) (v : Place) : ℝ :=
  if v.a = 0 then j.T m b else j.plan.t m b

variable {X : Type} [Fintype X] [DecidableEq X]

private structure Receipt (test : Bool) (m b : ℕ) (good : Shot → Prop)
    (f : Shot → ComplexMatrix X) (r : LaurentMatrix X) (ε c : ℝ) : Prop where
  paid : Laurent.Paid (j.plan.μ m) (j.fee test ε m b) r
  pays (S : Shot) (h : good S) (h0 : S.v.a = 0) : Laurent.Pays S.place (j.loc ε m b) r
  mild (S : Shot) (h : good S) : MatrixHeight.LocalBound S.v (1 / site j m b S.v) (f S)
  tiny (S : Shot) (h : good S) :
    ∀ z : Key → ℂˣ, (z .u : ℂ) = S.u → (z .t : ℂ) = S.y →
      MatrixHeight.LocalBound S.v (c / site j m b S.v) (Laurent.run S.σ z r - f S)

variable {m b : ℕ} {ε c U : ℝ} {M : HeightBudget} {f : Shot → ComplexMatrix X} {r : LaurentMatrix X}

private lemma affineBudget_eq (w x y : ℝ) : affineBudget w x y y = x * y := by unfold affineBudget; ring

private lemma paid (clip : TruncationBound M (cut j m b) r f U U)
    {R : Place → ℝ} (env : ∀ v, M.env v (R v) (R v))
    (light : Light R)
    (mean : (j.plan.μ m).mean R ≤ capAt j m)
    (hU : 0 ≤ U)
    {bill : ℝ}
    (hb : capAt j m * (U + M.rate * cut j m b) ≤ bill) :
    Laurent.Paid (j.plan.μ m) bill r := by
  refine ⟨fun v => R v * (U + M.rate * cut j m b), light.mul_const _, ?_, ?_, ?_⟩
  · intro v
    exact mul_nonneg (M.sound (env v)).1
      (add_nonneg hU (mul_nonneg M.rate_nonneg (cut_pos ..).le))
  · rw [mean_mul_const]
    exact le_trans (mul_le_mul_of_nonneg_right mean
      (add_nonneg hU (mul_nonneg M.rate_nonneg (cut_pos ..).le))) hb
  · intro v
    simpa only [HeightBudget.globalBound, affineBudget_eq, mul_add, mul_assoc] using clip.global v _ _ (env v)

private lemma site_pos (v : Place) : 0 < site j m b v := by
  unfold site
  split
  · exact j.T_pos ..
  · exact j.plan.t_pos ..

private lemma site_charge (S : Shot) :
    cut j m b / (2 * S.h (j.plan.K m) j.d.a) = (capAt j m / 2) / site j m b S.v := by
  unfold site cut Shot.h
  split
  · rw [CalibrationProblem.T, j.plan_h, div_div, div_div]
    congr 1
    rw [← mul_assoc, mul_comm (j.plan.t m b) 2, mul_assoc]
    rfl
  · rw [mul_one, div_div, div_div, mul_comm]

private lemma receipt {test : Bool}
    (clip : TruncationBound M (cut j m b) r f U U)
    (hk : M.k = j.plan.K m) (ha : M.a = j.d.a)
    (paid : Laurent.Paid (j.plan.μ m) (j.fee test ε m b) r)
    (mild : capAt j m * U ≤ j.common 1 m b)
    (loc : capAt j m * U ≤ j.loc ε m b)
    (deep : 2 * (1 - c) ≤ capAt j m) :
    Receipt j test m b M.good f r ε c := by
  have hs (v : Place) : capAt j m * U ≤ 1 / site j m b v := by
    apply mild.trans
    unfold site
    split
    · exact j.common_le_loc zero_le_one m b
    · exact j.common_le_arc zero_le_one m b
  refine ⟨paid, ?_, ?_, ?_⟩
  · intro S h h0
    apply (clip.global _ _ _ (M.shot h)).mono
    rw [HeightBudget.globalBound, affineBudget_eq, h0, zero_mul, zero_mul, zero_mul, add_zero, hk, ha]
    exact loc
  · intro S h
    apply (clip.shot S h).mono
    rw [HeightBudget.localBound, affineBudget_eq, zero_div, sub_zero, hk, ha]
    exact hs _
  · intro S h z hu ht
    apply (clip.error S h z hu ht).mono
    rw [HeightBudget.localBound, affineBudget_eq, hk, ha, site_charge]
    refine le_trans (sub_le_sub_right (hs S.v) _) ?_
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [deep]) (site_pos ..).le

end

/-! ## Simultaneous settlement -/

section

variable (j : CalibrationProblem p) {X : Rack}
variable {M : ℕ → HeightBudget} {f : ∀ m b, Shot → ComplexMatrix (X m b)}
variable {arc test : Bool} {w : TorusPaths.WidthProfile}

/-- Clips can be obtained on demand at this macro point. -/
@[expose] public def Offered (M : HeightBudget) (w : TorusPaths.WidthProfile) (m : ℕ)
    {Y : Presentation.Reg ℕ} (f : ∀ b, Shot → ComplexMatrix (Y b)) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ b c, 0 ≤ c → ∃ r,
    TruncationBound M c r (f b) (quota M.k K (w.width m b)) (quota M.k K (w.width m b))

private abbrev total (w : TorusPaths.WidthProfile) (K : ℝ) (m b : ℕ) :=
  quota (j.plan.K m) K (w.width m b)

private lemma bookings (hk : ∀ m, (M m).k = j.plan.K m)
    (off : ∀ᶠ m in j.plan.U, Offered (M m) w m (f m)) :
    ∃ (K : ℕ → ℝ) (r : ∀ m b, LaurentMatrix (X m b)), ∀ᶠ m in j.plan.U, 0 ≤ K m ∧
      ∀ b, TruncationBound (M m) (cut j m b) (r m b) (f m b)
        (total j w (K m) m b) (total j w (K m) m b) := by
  -- Pull the two choices outside the filter.
  have get (m) (h : Offered (M m) w m (f m)) :
      ∃ (K : ℝ) (r : ∀ b, LaurentMatrix (X m b)), 0 ≤ K ∧
        ∀ b, TruncationBound (M m) (cut j m b) (r b) (f m b) (total j w K m b) (total j w K m b) := by
    obtain ⟨K, h0, h⟩ := h
    rw [hk] at h
    choose r hr using fun b => h b (cut j m b) (cut_pos ..).le
    exact ⟨K, r, h0, hr⟩
  choose! K r h using get
  exact ⟨K, r, off.mono h⟩

private lemma settle (hst : arc ≤ test)
    (hw : w.ScaleBounded j)
    (hk : ∀ m, (M m).k = j.plan.K m)
    (ha : ∀ m, (M m).a = j.d.a)
    (hr : ∀ m, (M m).rate = slope j arc m)
    (budget : ∃ R : ℕ → Place → ℝ,
      j.d.clock.Sub (fun m => (j.plan.μ m).mean (R m)) ∧
      ∀ᶠ m in j.plan.U, Light (R m) ∧ ∀ v, (M m).env v (R m v) (R m v))
    (off : ∀ᶠ m in j.plan.U, Offered (M m) w m (f m)) :
    ∃ r : ∀ m b, LaurentMatrix (X m b),
      ∀ ε, 0 < ε → ∀ c, ∀ᶠ m in j.plan.U, ∀ᶠ b in cloud,
        Receipt j test m b (M m).good (f m b) (r m b) ε c := by
  obtain ⟨R, mean, env⟩ := budget
  obtain ⟨K, r, clips⟩ := bookings j hk off
  refine ⟨r, ?_⟩
  intro ε hε c
  have sub : ∀ᶠ m in j.plan.U, (j.plan.μ m).mean (R m) ≤ capAt j m :=
    mean.le (div_pos j.d.a_pos (by norm_num))
  have cheap := cheap_quota j K hw
  filter_upwards [env, sub, clips, j.cheap_common cheap zero_lt_one,
    j.cheap_common cheap (half_pos hε), fee_cut j arc (half_pos hε),
    (cap_grows j).eventually_ge_atTop (2*(1-c))] with m e μ cq mild fee low deep
  filter_upwards [mild, fee] with b mild fee
  apply receipt j (cq.2 b) (hk m) (ha m) _ mild _ deep
  · apply paid j (cq.2 b) e.2 e.1 μ (quota_nonneg cq.1)
    apply le_trans _ (fee_mono j hst hε.le m b)
    rw [mul_add, hr, ← j.fee_halves]
    exact add_le_add (fee.trans (j.common_le_fee _ (half_pos hε).le ..)) (low b)
  · exact fee.trans ((j.common_mono (half_le_self hε.le) ..).trans
      (j.common_le_loc hε.le ..))

end

/-! ## Using the receipts -/

open LocalWeights
variable [HasFullValueGroup] {u : LocalPriceExtension p} {X : Rack}
variable {f : ∀ m b, Shot → ComplexMatrix (X m b)} {test : Bool}

section
variable {j : CalibrationProblem p} {F : SelectedScales j.plan}
variable {good : ℕ → Shot → Prop}
variable {r : ∀ m b, LaurentMatrix (X m b)}

omit [HasFullValueGroup] in
private lemma models
    (h : ∀ c, ∀ᶠ i in F.V, ∀ᶠ b in cloud, Receipt j test (F.n i) b (good (F.n i))
      (f (F.n i) b) (r (F.n i) b) 1 c)
    (S : F.I → ℕ → Shot) (z : F.I → ℕ → Key → ℂˣ)
    (eye : HeightScale F) (A B : OperatorFamily F X)
    (env : ∀ᶠ i in F.V, ∀ᶠ b in cloud, good (F.n i) (S i b))
    (hv : ∀ i b, (S i b).v = eye.site)
    (ht : ∀ m b, site j m b eye.site = eye.tf m b)
    (zu : ∀ i b, (z i b .u : ℂ) = (S i b).u)
    (zt : ∀ i b, (z i b .t : ℂ) = (S i b).y)
    (run : ∀ i b, A i b = Laurent.run (S i b).σ (z i b) (r (F.n i) b))
    (target : ∀ᶠ i in F.V, ∀ᶠ b in cloud, B i b = f (F.n i) b (S i b)) :
    eye.Models A B := by
  refine ⟨⟨1, ?_⟩, ?_⟩
  · filter_upwards [h 0, env, target] with i recs hs hb
    filter_upwards [recs, hs, hb] with b recs hs hb
    rw [hb, ← ht, ← hv i b]
    exact recs.mild _ hs
  · intro c
    filter_upwards [h c, env, target] with i recs hs hb
    filter_upwards [recs, hs, hb] with b recs hs hb
    rw [Pi.sub_apply, Pi.sub_apply, run, hb, ← ht, ← hv i b]
    exact recs.tiny _ hs _ (zu ..) (zt ..)

variable {wa : Waist j.plan} {scr : ArchimedeanPhases j F wa}

private lemma allowed
    (settled : ∃ r : ∀ m b, LaurentMatrix (X m b),
      ∀ ε, 0 < ε → ∀ c, ∀ᶠ m in j.plan.U, ∀ᶠ b in cloud,
        Receipt j test m b (good m) (f m b) (r m b) ε c)
    (ch : PairedEvaluations u scr) (g : PairedOperator F X)
    (arch : ∀ᶠ i in F.V, ∀ᶠ b in cloud, good (F.n i) (scr.shot i b))
    (loc : ∀ᶠ i in F.V, ∀ᶠ b in cloud, good (F.n i) (ch.shot test i b))
    (matchup : ∀ᶠ i in F.V, ∀ᶠ b in cloud,
      g.panelArch i b = f (F.n i) b (scr.shot i b) ∧
      g.panelLoc i b = f (F.n i) b (ch.shot test i b)) :
    ch.Allowed test g := by
  obtain ⟨r, hr⟩ := settled
  have receipts (ε) (hε : 0 < ε) (c) := F.tendsto.eventually (hr ε hε c)
  refine ⟨fun m b _ => r m b, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro ε hε
    exact (receipts ε hε 0).mono fun _ hi => hi.mono fun _ recp => recp.paid
  · intro ε hε
    filter_upwards [receipts ε hε 0, loc] with i recs hs
    filter_upwards [recs, hs] with b recs hs
    exact recs.pays _ hs rfl
  · exact models (receipts 1 zero_lt_one) scr.shot scr.z _ _ _ arch (fun _ _ => rfl)
      (fun _ _ => by simp [HeightScale.arch, site]) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (matchup.mono fun _ hi => hi.mono fun _ hb => hb.1)
  · exact models (receipts 1 zero_lt_one) (ch.shot test) (ch.point test) _ _ _ loc (fun _ _ => rfl)
      (fun _ _ => by simp [HeightScale.loc, site]) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (matchup.mono fun _ hi => hi.mono fun _ hb => hb.2)

end

variable {n L : ℕ} [StateSpace.Facts] {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet D.clock z t tc L} {B : Base P} {d : ℕ}
variable {s : MeasurementStage (P.job d)} {A : Preset B} {w : TorusPaths.WidthProfile} {arc : Bool}

/-- A command matching an operator family with affordable clips is allowed. -/
public theorem allowed_of_offer (l : SimultaneousMarking A s u) (α : (P.job d).P)
    (g : PairedOperator s.f X)
    (hw : w.ScaleBounded (P.job d)) (hst : arc ≤ test)
    (off : ∀ᶠ m in D.U, Offered (heightBudget (l.mark m) arc s.s) w m (f m))
    (matchup : ∀ᶠ i in s.f.V, ∀ᶠ b in cloud,
      g.panelArch i b = f (s.f.n i) b (l.screen.shot i b) ∧
      g.panelLoc i b = f (s.f.n i) b ((l.charge α).shot test i b)) :
    (l.charge α).Allowed test g :=
  allowed
    (settle (P.job d) hst hw (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) l.budget off) _ _
    (l.arch_good.mono fun _ hi => hi.mono fun _ hb => hb arc)
    ((l.loc_good α).mono fun _ hi => hi.mono fun _ hb => hb arc test)
    matchup

end OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds.FourierTruncation
