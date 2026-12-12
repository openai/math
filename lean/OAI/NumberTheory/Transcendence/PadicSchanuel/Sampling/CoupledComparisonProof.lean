module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.CouplingStatement
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.TwoPlaceSampling
import OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.SampleSelection
import OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.AsymptoticErrors
import OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.LocalMarkovBounds
import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.Ultralimit
import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Compact

/-!
# Existence of coupled selections

First choose p-adic samples and phases. Then refine the archimedean
choices against tests that can depend on the chosen p-adic data. The
construction also imposes the compatibility conditions needed by the
archimedean templates.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.CoupledSelections

open Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.Calibration ThermalPrice Places PlaceComparison Filter Topology

section
variable {p : ℕ} [Fact p.Prime] [HasFullValueGroup] {u : LocalPriceExtension p} {v : Profile}
  {j : CalibrationProblem p} {J : Type} [Fintype J]

abbrev Query (J : Type) := ℕ → ℕ → J → ℝ

abbrev scaled (j : CalibrationProblem p) (w : Query J) : Query J :=
  fun n b k => w n b k / j.plan.h n

structure Kit (u : LocalPriceExtension p) (v : Profile) (j : CalibrationProblem p) (J : Type) [Fintype J] where
  src : ∀ n, Places.Source v (j.plan.μ n)
  a (n b : ℕ) : JointMean (j.plan.μ n) v (j.plan.t n b)
  l (n b : ℕ) : PadicJointMean (j.μ n) u v (j.T n b)
  lot (w : Query J) (n b : ℕ) :
    TwoPlaceBounds (a n b) (l n b) (w n b) (scaled j w n b) (stride j n)
  sel : GHZ.Selection v

variable (K : Kit u v j J)

omit [HasFullValueGroup] in
lemma risk_arch {μ : Law} {t : ℝ} (a : JointMean μ v t) (s : Set Arch) :
    (expectationSpace a).failureProbability (fun x => x.σ ∉ s) = μ.mass s := by
  simp only [ExpectationSpace.failureProbability, failureIndicator_not_mem]
  exact a.project _

lemma risk_paid {μ : ProductFormula.Law p} {t : ℝ} (l : PadicJointMean μ u v t) (s : Set (ProductFormula.PadicAlgEquiv p)) :
    (padicExpectationSpace l).failureProbability (fun x => x.σ ∉ s) = μ.mass s := by
  simp only [ExpectationSpace.failureProbability, failureIndicator_not_mem]
  exact l.project _

/-! ## Left (p-adic) -/

abbrev left : SelectionProblem j.plan.U j.P (Query J) where
  m := j.massFloor
  pos := j.massFloor_pos
  Ω n b := PadicSample u v (j.T n b)
  Z w n b := PadicPhase u (scaled j w n b)
  expectationSpace n b := padicExpectationSpace (K.l n b)
  bounds w n b := (K.lot w n b).paid
  packet n _ s x := x.σ ∈ j.packet n s
  must _ _ _ := True
  mass := j.mass.mono fun _ hn _ s => (hn s).trans_eq (risk_paid ..).symm
  low := .of_forall fun n => .of_forall fun _ => by
    rw [ExpectationSpace.failureProbability_true]
    exact mul_nonneg (by norm_num) (j.massFloor_pos n).le

lemma cheap_left (w : Query J)
    {X : ℕ → ℕ → Type} [∀ n b, Fintype (X n b)]
    (r : ∀ n b, Row J (X n b)) {d : ℕ → ℕ → ℝ} (hd : j.plan.Fits d)
    (h : ∀ δ, 0 < δ → ∀ᶠ n in j.plan.U, ∀ᶠ b in cloud,
      (r n b).Valid (j.plan.μ n) (d n b) (δ * j.massFloor n) (j.common δ n b))
    {ε : ℝ} (hε : 0 < ε) :
    (left K).HasSmallFailure w (fun n b x z =>
      |readingₚ (r n b) x z.val - (K.lot w n b).target (r n b)| ≤ ε * d n b) := by
  intro η hη
  obtain ⟨δ, hδ, low⟩ := loss_common j hd hε hη
  filter_upwards [h δ hδ, low] with n hn hl
  filter_upwards [hn, hl] with b hb hl
  exact ((K.lot w n b).padic_failureBound hb hε).mono hl

variable {K} (L : (left K).Selection)

abbrev token (w : Query J) (s : j.P) (a : L.I) (b : ℕ) : Token p J :=
  ⟨(L.x a b s).σ, (L.z w a b s).val⟩

/-! ## Right (archimedean) -/

lemma mandatory (K : Kit u v j J) (n : ℕ) :
    ∀ᶠ b in cloud,
      (expectationSpace (K.a n b)).failureProbability (· ∈ K.sel.good (j.plan.t n b)) ≤ (1/4) * 1 := by
  have ht : Tendsto (j.plan.t n) cloud (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨j.plan.t_small n, .of_forall (j.plan.t_pos n)⟩
  filter_upwards [ht.eventually (K.sel.mass (K.src n) (by norm_num : (0:ℝ) < 1/4))]
    with b hb
  rw [mul_one, ← sub_le_sub_iff_left (1 : ℝ), ← ExpectationSpace.failureProbability_not, ExpectationSpace.failureProbability]
  simp only [failureIndicator_not_mem]
  exact hb (K.a n b)

abbrev right : SelectionProblem L.V Unit (Query J) where
  m _ := 1
  pos _ := zero_lt_one
  Ω a b := Sample v (j.plan.t (L.a a) b)
  Z w a b := ComplexPhase (w (L.a a) b)
  expectationSpace a b := expectationSpace (K.a (L.a a) b)
  bounds w a b := (K.lot w (L.a a) b).arch
  packet _ _ _ _ := True
  must a b x := x ∈ K.sel.good (j.plan.t (L.a a) b)
  mass := .of_forall fun _ _ _ => by rw [ExpectationSpace.failureProbability_not, ExpectationSpace.failureProbability_true, sub_zero]
  low := .of_forall fun a => mandatory K (L.a a)

lemma cheap_right (w : Query J)
    {X : L.I → ℕ → Type} [∀ a b, Fintype (X a b)]
    (r : ∀ a b, Row J (X a b)) {d : ℕ → ℕ → ℝ} (hd : j.plan.Fits d)
    (h : ∀ δ, 0 < δ → ∀ᶠ a in L.V, ∀ᶠ b in cloud,
      let n := L.a a
      (r a b).Valid (j.plan.μ n) (d n b) (δ * j.massFloor n) (j.arc δ n b))
    {ε : ℝ} (hε : 0 < ε) :
    (right L).HasSmallFailure w (fun a b x z =>
      |reading (r a b) x z.val - (K.lot w (L.a a) b).target (r a b)| ≤ ε * d (L.a a) b) := by
  intro η hη
  obtain ⟨δ, hδ, low⟩ := loss_arc j hd hε hη
  filter_upwards [h δ hδ, L.tends.eventually low] with a ha hl
  filter_upwards [ha, hl] with b hb hl
  exact ((K.lot w (L.a a) b).arch_failureBound hb hε).mono (hl.trans_eq (mul_one _).symm)

variable {L} (R : (right L).Selection)

abbrev foam : SelectedScales j.plan where
  I := R.I
  V := R.V
  n i := L.a (R.a i)
  tendsto := L.tends.comp R.tends
  σ i _ b := (R.x i b ()).σ
  mem _ _ _ := Set.mem_univ _
  price i _ b := (R.x i b ()).P

lemma ready (i s) : GHZ.Ready ((foam R).env i s) :=
  K.sel.ready _ rfl (fun b => R.x i b ()) (fun _ => rfl) (R.required i ())

abbrev z (w : Query J) (i : R.I) (b : ℕ) := (R.z w i b ()).val

lemma avoid (r : L.I → ℕ → Set Arch)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in R.V, ∀ᶠ b in cloud,
      (j.plan.μ (L.a (R.a i))).mass (r (R.a i) b) ≤ ε) :
    ∀ᶠ i in R.V, ∀ᶠ b in cloud, (R.x i b ()).σ ∉ r (R.a i) b := by
  refine (R.reliable (fun _ _ _ => 0) (fun a b x => x.σ ∉ r a b) ?_).mono fun _ hi => hi ()
  intro ε hε
  apply R.reflect
  exact (h ε hε).mono fun i hi => hi.mono fun b hb =>
    (risk_arch (K.a (L.a (R.a i)) b) _).trans_le (hb.trans_eq (mul_one _).symm)

lemma easy : ComplexPoints.AvoidsSmallExceptions (foam R) := fun r h =>
  (avoid R (fun a => r (L.a a)) (fun ε hε => (foam R).eventually (h ε hε))).mono
    fun _ hi _ => hi

lemma match_arch (w : Query J)
    {X : L.I → ℕ → Type} [∀ a b, Fintype (X a b)]
    (r : ∀ a b, Row J (X a b)) {d : ℕ → ℕ → ℝ} (hd : j.plan.Fits d)
    (h : ∀ δ, 0 < δ → ∀ᶠ i in R.V, ∀ᶠ b in cloud,
      let n := L.a (R.a i)
      (r (R.a i) b).Valid (j.plan.μ n) (d n b) (δ * j.massFloor n) (j.arc δ n b))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in R.V, ∀ᶠ b in cloud,
      let n := L.a (R.a i)
      let t := r (R.a i) b
      |reading t (R.x i b ()) (z R w i b) - (K.lot w n b).target t| ≤ ε * d n b :=
  (R.pass w _ (cheap_right L w r hd (fun δ hδ => R.reflect _ (h δ hδ)) hε)).mono
    fun _ hi => hi ()

/-! ## Comparing -/

variable (w : Query J) (s : j.P)

abbrev padicSelection : PadicSelection u j (foam R) J where
  σ i b := (L.x (R.a i) b s).σ
  price i b := (L.x (R.a i) b s).P
  y i b := (L.z w (R.a i) b s).val

omit [HasFullValueGroup] in
lemma via {P A Z ε d : ℝ} (hp : |P - Z| ≤ ε/2 * d) (ha : |A - Z| ≤ ε/2 * d) :
    |P - A| ≤ ε * d := by
  refine (abs_sub_le P Z A).trans ?_
  rw [abs_sub_comm Z]
  exact (add_le_add hp ha).trans_eq (by rw [← add_mul, add_halves])

omit [HasFullValueGroup] in
lemma via_le {P A Z ε d : ℝ} (hp : P ≤ Z + ε/2 * d)
    (ha : |A - Z| ≤ ε/2 * d) :
    P ≤ A + ε * d := by
  linarith only [hp, (abs_le.mp ha).1]

lemma agreesWith : (padicSelection R w s).AgreesWith w (z R w) where
  radius i b k := (L.z w (R.a i) b s).radius k
  realize i b k := (L.z w (R.a i) b s).realize k
  ease r h := by
    refine (R.tends.eventually (L.reliable w (fun n b x => x.σ ∉ r n b) ?_)).mono
      fun _ hi => hi s
    intro ε hε
    apply (foam R).eventually_iff.mp
    exact (h ε hε).mono fun i hi => hi.mono fun b hb =>
      (risk_paid (K.l ((foam R).n i) b) _).trans_le hb
  archEase r h := avoid R (fun a b => r (L.a a) b (token L w s a b)) h
  same X inst r d hd h ε hε := by
    have p := L.pass w _ (cheap_left K w r hd
      (fun δ hδ => (foam R).eventually_iff.mp (h δ hδ)) (half_pos hε))
    have a := match_arch R w (fun i => r (L.a i)) hd
      (fun δ hδ => (h δ hδ).mono fun _ hi => hi.mono fun _ hb =>
        hb.mono le_rfl le_rfl (j.common_le_arc hδ.le _ _))
      (half_pos hε)
    filter_upwards [R.tends.eventually p, a] with i hp ha
    filter_upwards [hp s, ha] with b h₁ h₂
    exact via h₁ h₂
  arc X inst r d hd h ε hε := by
    have a := match_arch R w (fun i b => r (L.a i) b (token L w s i b)) hd
      (fun δ hδ => (h δ hδ).mono fun _ hi => hi.mono fun _ hb => hb.1)
      (half_pos hε)
    filter_upwards [a, h _ (half_pos hε)] with i ha hi
    filter_upwards [ha, hi] with b h₁ h₂ y hy
    let n := L.a (R.a i)
    let t := r n b (token L w s (R.a i) b)
    have pt := (K.lot w n b).upperₚ t (L.x (R.a i) b s) y hy
      (j.loc_pos (half_pos hε) n b).le h₂.2
    rw [CalibrationProblem.loc, mul_div_cancel₀ _ (j.T_pos n b).ne'] at pt
    exact via_le (pt.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left h₂.1.card (half_pos hε).le))) h₁

lemma hasCoupledSelection : HasCoupledSelection u j (foam R) J := fun w =>
  ⟨z R w, fun i b k => (R.z w i b ()).radius k,
    fun s => ⟨padicSelection R w s, fun i b => L.mem (R.a i) b s, agreesWith R w s⟩⟩

end

public theorem of_phaseSelection_and_twoPlaceBounds (sel : GHZ.Select) (twin : HasTwoPlaceBounds) : CoupledSelections := by
  intro p _ _ u v ht hc j h J _
  let K : Kit u v j J := {
    src n := (h n).1
    a n b := ((h n).1 _ (j.plan.t_pos n b)).some
    l n b := ((h n).2 _ (j.T_pos n b)).some
    lot w n b := (twin p u v _ ht hc (h n) J _ _ _ _ _ _ _
      (fun k => by
        rw [CalibrationProblem.T, scaled, mul_assoc, mul_div_cancel₀ _ (j.plan.h_pos n).ne'])
      (stride_pos j n)).some
    sel := (sel v ht hc).some }
  obtain ⟨L⟩ := (left K).nonempty_selection
  obtain ⟨R⟩ := (right L).nonempty_selection
  exact ⟨foam R, focus (easy R), easy R, ready R, hasCoupledSelection R⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.CoupledSelections
