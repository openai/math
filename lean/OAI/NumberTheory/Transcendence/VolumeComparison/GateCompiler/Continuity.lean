module

public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Guarantee
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.FourierActionProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.FourierRealizationProof
import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Analytic

/-!
# LiftConstruction and manifest

See credits in imported files. In particular for continuity of the
expression itself we specialize Gust's Zoom theorem, not needing
the sampling content of that theorem here. Capsule propagation
will only need continuity at individual gates; these are
`Rig.Focus` conditions.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

open OAI.NumberTheory.Transcendence.Schanuel Presentation VolumeComparison Puiseux Filter Topology

variable {K : Type} [Field K]

private lemma gates_collect {Y : Reg ℕ} {r : Rig K Y}
    (guardA : r.A.Sealed (1, 0) r.L)
    {P : Fleet Bool K Y → Prop}
    (a : Rig.gates r.A P) (d : Rig.gates r.D P) :
    r.Gates P := by
  refine ⟨a, d, ?_⟩
  obtain ⟨_, _, h⟩ := guardA
  rw [← h] at a
  exact a.2

private lemma gates_forall {Y : Reg ℕ} {r : Rig K Y}
    {α : Sort*} {P : α → Fleet Bool K Y → Prop}
    (h : ∀ t, r.Gates (P t)) :
    r.Gates (fun g => ∀ t, P t g) where
  A := Pairing.Term.all_iff.mpr fun x hx t => Pairing.Term.all_iff.mp (h t).A x hx
  D := Pairing.Term.all_iff.mpr fun x hx t => Pairing.Term.all_iff.mp (h t).D x hx
  one t := (h t).one

private lemma spot_of_sturdy {j : Job K} {σ : K →+* ℂ} {i : ℕ} {t c : ℝ}
    (h : j.Both fun _ g => j.Sturdy σ t c (g i)) (θ : Spin) :
    j.Both fun _ g => (j.port σ θ).Spot t c (g i) :=
  h.imp fun _ _ g => ⟨(g θ).1, (g θ).2⟩

section

variable {j : Job K} {k : ℝ} {hk : 2 ≤ k} {n L N M w D : ℕ} {ε : ℝ}
variable {Z : Reg ℕ} {r : Rig K (j.X.prod Z)}

private lemma outings [OperatorBounds] (l : 1 < L)
    {F : Pod ℕ} {σ : K →+* ℂ} (hf : F.Check) (hv : j.View k n N F σ)
    (t : ℕ → Spin) :
    (stage hk n L).AdmissibleEvaluation N j.A F.C (Rig.ports j.toPrescribedBranch σ t) ∧
    (stage hk n L).AdmissibleEvaluation N j.D F.C (Rig.ports j.toPrescribedBranch σ t) := by
  have h : ∀ᶠ i in F.b.U,
      j.Both fun _ g => (j.port σ (t i)).Spot (F.b.t i) (N * signal k n) (g i) := by
    rw [hf.t]
    exact Filter.Eventually.mono hv.rated fun _ hi => spot_of_sturdy hi ..
  exact ⟨⟨hf.trial hk l, hf.east, h.mono fun _ h => h.1⟩,
    ⟨hf.trial hk l, hf.east, h.mono fun _ h => h.2⟩⟩

private lemma lift_from_witnesses
    (a : (stage hk n L).ApproximationWitness N M w D ε j.A r.G r.A)
    (d : (stage hk n L).ApproximationWitness N M w D ε j.D r.G r.D)
    (l : 1 < L) (wM : w ≤ M) (width : r.L = w * signal k n) :
    j.Capsule hk n L N M w D ε r := by
  have rp : 0 < signal k n := (stage hk n L).hR
  have guardA : r.A.Sealed (1, 0) r.L := width ▸ a.guard
  have spot (i) (p : Port Bool K .arch) (t c : ℝ) (ht : 0 < t) (hc : 0 ≤ c)
      (h : j.Both fun _ g => p.Spot t c (g i)) :
      r.Gates fun g => p.Spot t (2^M * c) (g i) :=
    gates_collect guardA (a.spot i p _ _ ht hc h.1) (d.spot i p _ _ ht hc h.2)
  refine
    { powered := l
      approxInput := a
      approxReference := d
      width := width
      form := ?_
      carries := ?_
      spot := spot
      outings := fun _ _ t hf hv => outings l hf hv t
      focus := ?_
      cost := ?_ }
  · refine ⟨⟨guardA, width ▸ d.guard⟩, ?_, a.size.le, d.size.le, a.marks, d.marks, a.stage⟩
    rw [width]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr wM) rp.le
  · exact fun i s h => gates_collect guardA (a.carries i s h.1) (d.carries i s h.2)
  · intro _ F σ hf hv
    refine ⟨?_, ?_, ?_⟩
    · rw [hf.t]
      refine Filter.Eventually.mono hv.rated fun i hi => ?_
      unfold PrescribedBranch.Sturdy
      refine gates_forall fun θ => ?_
      exact (spot i (j.port σ θ) _ _ (tick_pos i)
        (mul_nonneg (Nat.cast_nonneg _) rp.le) (spot_of_sturdy hi θ)).imp
        fun _ g => ⟨g.rated, g.det⟩
    · refine a.reads.imp ?_
      rintro ⟨g, _⟩ _ ⟨q, _, gates, _, play⟩ x
      have eq : j.actionAt F σ g x = j.action F σ q x :=
        funext fun t => play _ _ (outings l hf hv t).1 _
      exact eq ▸ hv.fluid q gates x
    · refine d.reads.imp ?_
      rintro ⟨g, _⟩ _ ⟨q, _, gates, _, play⟩ x
      have eq : j.actionAt F σ g x = j.action F σ q x :=
        funext fun t => play _ _ (outings l hf hv t).2 _
      exact eq ▸ hv.still q gates x
  · intro _ F σ t hf hv
    have h := outings (hk := hk) l hf hv t
    exact ⟨a.cost _ _ h.1, d.cost _ _ h.2⟩

end

theorem LiftConstruction.of_prerequisites [PairApproximation] : LiftConstruction := by
  constructor
  intro N ε he
  obtain ⟨c⟩ := PairApproximator.available N he
  refine ⟨c.M, c.w, c.D, c.w_pos, c.w_le, ?_⟩
  intro K _ j k hk n h
  obtain ⟨L, l, ta, td⟩ := h.tepid
  let pair := fun t => cond t j.A j.D
  have offers : ∀ t, (stage hk n L).InputBounds N (pair t)
    | false => ⟨h.crew, td, h.depthD⟩
    | true => ⟨h.crew, ta, h.depthA⟩
  obtain ⟨Z, b, p⟩ := c.send (stage hk n L) pair offers
  obtain ⟨A, a⟩ := p true
  obtain ⟨D, d⟩ := p false
  exact ⟨L, Z, ⟨A, D, b, _⟩, lift_from_witnesses a d l c.w_le rfl⟩

/-! ### Rooms -/

lemma gale_hol {J L : Type*} [Fintype J] [CommRing L] {σ : L →+* ℂ} {z : J → ℂ}
    {f : Puiseux J L} (h : ∀ᶠ y in 𝓝 z, Absolute σ y f) :
    DifferentiableAt ℂ (fun y => eval σ y f) z := by
  have k : z ∈ closure (Set.univ.pi fun j => (Metric.closedBall 0 ‖z j‖)ᶜ) := by
    rw [closure_pi_set]
    intro j _
    dsimp only
    rw [closure_compl, interior_closedBall']
    simp
  obtain ⟨y, hy, g⟩ := ((mem_closure_iff_frequently.mp k).and_eventually h).exists
  exact g.holomorphic (fun j => by simpa using hy j (Set.mem_univ j)) h.self_of_nhds.regular

namespace Room

variable {R : Room K} {d : ℕ+} {p : Port Bool K .arch} {D c : ℕ}

lemma Here.cost_nonneg (h : R.Here d p) (D : ℕ) : 0 ≤ R.cost d D p :=
  mul_nonneg (add_nonneg (mul_nonneg R.H_nonneg (Nat.cast_nonneg _)) R.W_nonneg)
    (sub_nonneg.mpr ((Real.log_nonpos (by positivity) (h.low.le.trans R.rw_le)).trans zero_le_one))

lemma Here.near (h : R.Here d p) :
    ∀ᶠ z in 𝓝 p.z, R.Here d ⟨p.σ, z⟩ := by
  filter_upwards [
    (continuous_apply true).norm.continuousAt.eventually (gt_mem_nhds h.small),
    (continuous_apply false).continuousAt.eventually_ne h.nz,
    ((continuous_apply false).norm.pow _).continuousAt.eventually (gt_mem_nhds h.low)]
    with z a b c using ⟨h.mem, a, b, c⟩

lemma Includes.angles {a : PrescribedBranch K} {σ : K →+* ℂ} (h : R.Includes a)
    (hs : σ ∈ R.P) (θ : Spin) : R.Here a.d (a.port σ θ) := by
  have tint_eq (j) : ‖(a.port σ θ).z j‖ = Real.exp (-(a.S j / (a.e j).val)) := norm_tint ..
  refine ⟨hs, ?_, ?_, ?_⟩
  · simpa [tint_eq, PrescribedBranch.e] using h.small
  · exact norm_pos_iff.mp (by rw [tint_eq]; exact Real.exp_pos _)
  · -- as in Jet/Ripple.norm_tint_pow
    rw [tint_eq, ← Real.exp_nat_mul, mul_neg]
    change Real.exp (-((a.d : ℕ) * (a.S false / (a.d : ℕ)))) < R.rw
    rw [mul_div_cancel₀ _ (by exact_mod_cast a.d.pos.ne')]
    exact h.low

open scoped Matrix.Norms.L2Operator in
lemma Fits.amplifier {X : Type} [Fintype X] [DecidableEq X] {g : Air Bool K X}
    (h : R.Fits d D c g) (hp : R.Here d p) : Amplifier p (c * R.cost d D p) g where
  det := (h p hp).det
  inverse := (h p hp).qualified.forward
  hol x y := gale_hol (hp.near.mono fun _ hz => (h _ hz).qualified.1.abs x y)
  bound := by
    refine le_trans (Real.posLog_le_posLog ((neg_nonpos.mpr zero_le_one).trans (norm_nonneg _))
      (ValuationType.on_arch.mp (h p hp).rated.1.cost)) ?_
    rw [Real.posLog_apply, Real.log_exp, div_one]
    exact max_le (mul_nonneg (Nat.cast_nonneg _) (hp.cost_nonneg D)) le_rfl

end Room

/-! ### Manifest -/

private lemma manifest [NumberField K] {j : Job K} {k} {hk : 2 ≤ k}
    {n L N M w D ε R mode s} {Z : Reg ℕ} {r : Rig K (j.X.prod Z)}
    (h : j.Stamp k n N R mode s)
    (c : j.Capsule hk n L N M w D ε r) :
    j.Manifest hk n L M R mode s r := by
  have fits (i) : r.Gates fun g => R.Fits j.d (mode i) (2^M) (g i) := by
    unfold Room.Fits
    refine gates_forall fun p => gates_forall fun hp => ?_
    push_cast
    exact c.spot i p 1 _ one_pos (hp.cost_nonneg _)
      ((h.fits i).imp (fun _ _ g => by simpa using g p hp))
  refine
    { reference := c.approxReference.wire_gates h.reference
      carries := fun i => c.carries i _ (h.carries i)
      fits := fits
      fluid := ?_
      listed := ?_ }
  · intro _ F σ hf hσ
    have focus := c.focus _ _ hf (h.view F σ hf hσ)
    let := zoom
    refine ⟨(Zoom.summand r j.toPrescribedBranch ⟨1, fun _ => 1, inferInstance, fun _ => inferInstance⟩
      fourierAmplification F σ r.A (focus.safe.mono fun _ g => g.A) focus.fluid).fluid, ?_⟩
    -- as in ZoomProof
    exact fun _ _ => Sheet.play_congr _ _ _ (Pairing.Term.All.imp focus.still fun _ _ g => g _ _ _)
  · intro _ F σ t hf hσ
    have focus := c.focus _ _ hf (h.view F σ hf hσ)
    have free (i) : r.Gates fun g => (j.port σ (t i)).Free (g i) :=
      (fits i).imp fun _ g => (g _ (h.includes.angles hσ (t i))).free
    have metered : ∀ᶠ i in F.b.U, r.Gates fun g =>
        (j.port σ (t i)).Spot (F.b.t i) (2^M * (N * signal k n)) (g i) :=
      focus.safe.mono fun i g => g.imp fun _ f => ⟨(f (t i)).1, (f (t i)).2⟩
    have tr := hf.trial hk (n := n) c.powered
    exact ⟨
      ⟨⟨tr, hf.east, inferInstance, rounds_exp, ⟨M, c.form.stage⟩, ⟨_, c.form.marksA⟩,
        ⟨_, metered.mono fun _ g => g.A⟩⟩, fun i => (free i).A, rfl⟩,
      ⟨⟨tr, hf.east, inferInstance, rounds_exp, ⟨M, c.form.stage⟩, ⟨_, c.form.marksD⟩,
        ⟨_, metered.mono fun _ g => g.D⟩⟩, fun i => (free i).D, rfl⟩ ⟩

lemma manifestGuarantee : GateEvaluationLaws where
  manifests := manifest
  angles θ h hm := h.angles hm θ
  read h hp := ⟨h.amplifier hp, Room.Fits.amplifier (fun p h' => (h p h').inv) hp⟩

theorem InputApproximationLaws.of_prerequisites : OperatorBounds → LiftConstruction → InputApproximationLaws :=
  fun a b => ⟨a, b, manifestGuarantee⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
