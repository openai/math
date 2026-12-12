module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.Deposit
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.FieldBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.FiniteMonodromy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.KernelCovers
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.UnramifiedCovers
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.PuncturedLines
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DepthBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Center
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.BallEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.EnergyComparison

/-!
# Hole cost bound

Billing: compare with fare, using a trivializing roof to read the cost.
Cost for translated and recentered data agrees exactly.

H6: apply Jacket and Schwarz. Choose wide-collar width π so the constants
from Jacket are simple; any fixed positive log width would do.

Outlay (field cost via covers): lift admissibility; read the bill for
the tariff primitive upstairs via Glass. Change upstairs by Pearl.
Also cf. Tall/Yard for descent in a mesh setting.

Project credits; especially also PeriodBounds.StateSpace.Beta.MenuProof and PeriodBounds.HodgeBounds.CalibrationTransfer.
Adaptations/copies below.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open TopologicalSpace Moor Arena SurfaceEnergy Metric Filter OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped NNReal Topology UpperHalfPlane

section Billing

variable [Digit] {U : Opens ℂ}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {p : S → U}
  {X : Type} [Alphabet X]

section
variable (Y : Type → Type 1) [Wires Y] [∀ Z, MetricSpace (Y Z)] [IsometricGates Y]

private def loopRun (X : Type) : Equiv.Perm X →* (Y X ≃ᵢ Y X) where
  toFun e := {
    toFun := run e
    invFun := run (invG e)
    left_inv := run_inv _
    right_inv := run_inv' _
    isometry_toFun := isometry_run _
  }
  map_one' := IsometryEquiv.ext (fun x => run_id x)
  map_mul' g h := IsometryEquiv.ext (fun x => run_seq (A := X) (B := X) (C := X) h g x)

-- If ρ factors through the roof.
omit [Digit] [Alphabet X] in
private lemma loop_ker (ρ : deck p →* Equiv.Perm X)
    (r : Roof p) (τ : deck r.b → Equiv.Perm X) (agr : ∀ γ, τ (r.ψ γ) = ρ γ) :
    r.ψ.ker ≤ ((loopRun Y X).comp ρ).ker := by
  intro γ (h : r.ψ γ = 1)
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← agr, h, ← r.ψ.map_one, agr,
    map_one, map_one]

open scoped Alphabet in
private lemma charged [Mooring.{1}] [Ticket.{1}] [IsSurface S]
    [∀ Z, WSpace (Y Z)] [PreservesInterpolation Y]
    [Space (Y X)] [CompleteSpace (Y X)] [DiskSpace (Y X)] [PureSpace (Y X)]
    (hp : Reg p) (hh : Hol p) (hc : Nonempty (Cap U))
    (ρ : deck p →* Equiv.Perm X) {x y : S} {l : ℝ} (h : Twins U (p x) (p y) l)
    (a b : Y X) : ∃ c, LabelCharge ρ x y l a b c := by
  let σ := (loopRun Y X).comp ρ
  have fin : (Set.range σ).Finite :=
    (Set.finite_range (loopRun Y X)).subset (Set.range_comp_subset_range ρ (loopRun Y X))
  have hw (γ) : WMap (σ γ) := PreservesInterpolation.wMap_run (X := Y) (A := X) (B := X) (ρ γ)
  have : Nonempty (Y X) := ⟨a⟩
  have sh := Mooring.shape.{1} h
  have law := Ticket.law (x := ends x y) (ends a b) hp hh hc hw fin sh.legal
    (fun i => by rw [sh.center]; cases i <;> rfl)
  refine ⟨_, ⟨σ, hw, fin, (fun _ _ => rfl), law, rfl⟩, ?_⟩
  intro r τ agr
  symm
  exact Mooring.fare_eq r h (loop_ker Y ρ r τ agr) law
    (fun γ => by rw [agr]; rfl) (fun γ => by rw [agr]; rfl)

end

open scoped Alphabet in
private lemma pickRoof [IsSurface S] [Hoist]
    (hp : Reg p) (hh : Hol p) (hc : Nonempty (Cap U))
    (ρ : deck p →* Equiv.Perm X) :
    ∃ (r : Roof p) (τ : deck r.b → Equiv.Perm X), ∀ γ, τ (r.ψ γ) = ρ γ := by
  obtain ⟨r, hr⟩ := Hoist.small_roof hp hh hc ρ.ker (Subgroup.finiteIndex_ker _)
  let e := r.ψ.liftOfSurjective (G₃ := Equiv.Perm X) r.ψ_surj
  exact ⟨r, e ⟨ρ, hr⟩, fun γ => congrArg (fun z => z.val γ) (e.symm_apply_apply _)⟩

end Billing

public theorem Billing.of_prerequisites
    [Mooring.{1}] [Ticket.{1}] [Hoist] [Portage]
    [TabIsometry.{1,1}] [Arena.Facts] : Billing := by
  refine ⟨fun hp hh hc _ _ ρ => pickRoof hp hh hc ρ, ?_⟩
  intro _ U S _ _ _ p hp hh hc A _ X _ _ ρ x y l h a b
  obtain ⟨r, τ, agr⟩ := pickRoof hp hh hc ρ
  have tw : Twins U (r.b (r.q x)) (r.b (r.q y)) l := by rwa [r.comm, r.comm]
  obtain ⟨c, base⟩ := charged A.S hp hh hc ρ h a b
  have shift (t : ℝ) : LabelCharge ρ x y l (A.shift a t) (A.shift b t) c := by
    obtain ⟨d, sh⟩ := charged A.S hp hh hc ρ h (A.shift a t) (A.shift b t)
    have : d = c := by
      rw [← sh.tab r τ agr, ← base.tab r τ agr]
      simp_rw [A.run_shift]
      exact TabIsometry.map r tw (A.wMap_shift t)
        (Isometry.of_dist_eq (fun _ _ => A.dist_shift_shift ..)) _ _
    exact this ▸ sh
  refine ⟨c, base, shift, ?_⟩

  intro G hf ht t T ha hb
  let a₀ := A.shift a t
  let b₀ := A.shift b t
  have := hf.young X
  obtain ⟨d, recd⟩ := charged G.S hp hh hc ρ h (G.record a₀) (G.record b₀)
  let σ (γ : deck r.b) : X ≃+ X :=
    { toEquiv := τ γ, map_add' := by obtain ⟨γ, rfl⟩ := r.ψ_surj γ; rw [agr]; exact ht γ }
  have : d = c := by
    rw [← recd.tab r τ agr, ← (shift t).tab r τ agr]
    unfold Roof.tab
    let v := Sum.elim (fun γ => run (τ γ) a₀) (fun γ => run (τ γ) b₀)
    have capped : ∀ i, Caps 0 T (v i)
      | .inl γ => ha.run (σ γ)
      | .inr γ => hb.run (σ γ)
    have eq : Sum.elim (fun γ => run (τ γ) (G.record a₀))
        (fun γ => run (τ γ) (G.record b₀)) = (fun i => G.record (v i)) := by
      funext i
      cases i with
      | inl γ => exact (G.record_run ha (σ γ)).symm
      | inr γ => exact (G.record_run hb (σ γ)).symm
    rw [eq, hf.fee_record ((Portage.clean r).duo_legal tw) v ha.ordered capped]
  exact this ▸ recd

public theorem LabelInvoice.billed [Digit] {U : Opens ℂ}
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {p : S → U}
    {A : Arena} {X : Type} [Alphabet X] [AddCommGroup X]
    {ρ : deck p →* Equiv.Perm X} {x y : S} {l : ℝ} {a b : A X} {c d : ℝ}
    (inv : LabelInvoice ρ x y l a b c)
    (r : Roof p) (τ : deck r.b → Equiv.Perm X) (agr : ∀ γ, τ (r.ψ γ) = ρ γ)
    (h : c ≤ d) : r.Billed (r.q x) (r.q y) l τ a b d where
  base := (inv.base.tab r τ agr).trans_le h
  translated t := ((inv.shift t).tab r τ agr).trans_le h
  recost G hf ht t T ha hb := by
    have eq := inv.record G hf (fun γ => by rw [← agr]; exact ht _) t T ha hb
    exact (eq.tab r τ agr).trans_le h

-- Cf. Depth.span_global (Crowd).
public theorem Fits.tension_every_iff [Keel] [Hull] {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [IsSurface S] {k : Kind} {p : k.Plane → S} {g : ConformalMetric S}
    {X : Type*} [PseudoMetricSpace X] {f : k.Plane → X} {L : ℝ≥0}
    (hg : Fits k p g) (hp : Model k p) :
    (∀ x, g.BondDomination p f x L) ↔ LipschitzWith L f := by
  obtain ⟨u, hu⟩ := Keel.plane_gown k
  have := Hull.simply_plane k
  simp only [(Keel.pull hg hu).tension hp.hol hp.cover.isLocalHomeomorph,
    ConformalMetric.lipschitz_iff, Keel.d_eq hu, lipschitzWith_iff_dist_le_mul]

-- Cf. coverDepthLaw_holds, Heat.fleet_coast; here using tension.
private lemma fit_house [Keel] [Hull] [Digit] {U : Opens ℂ} {p : ℍ → U}
    (hp : Fleet .hyp p) {g : ConformalMetric U} (hg : Fits .hyp p g)
    {A : Arena} {X : Type} {ρ : deck p →* Equiv.Perm X} {f : ℍ → A X}
    (eqv : ∀ γ x, f (γ.val x) = run (ρ γ) (f x))
    {L : ℝ≥0} (lip : LipschitzWith L f) :
    Coast g p ∧ A.House g ρ f := by
  have : Nonempty U := ⟨p default⟩
  obtain ⟨d, hd⟩ := Depth.exists_ge g L
  exact ⟨⟨Hull.model_reg hp.toModel, hp.hol, .inr ⟨p, hp, hg⟩⟩, eqv, d,
    fun x => ((hg.tension_every_iff hp.toModel).mpr lip x).mono (hd _)⟩

namespace Deposit

open Real (exp)
open scoped Real

private structure Depths (C D k : ℝ) : Prop where
  big : 2 ≤ k
  half : exp (-D*k + π) < exp (-C*k) / 2
  loss : exp ((C+1)*k) * (4 / exp (-C*k) * exp (-D*k + π)) ≤ exp (-k)

private lemma depths_ev (C : ℝ) : ∀ᶠ D in atTop, ∀ᶠ k in atTop, Depths C D k := by
  filter_upwards [eventually_ge_atTop (C + 1), eventually_ge_atTop (2*C + 3)] with D h₁ h₂
  filter_upwards [eventually_ge_atTop (π + 4)] with k hk
  have h : 2 ≤ k := by linarith [Real.pi_pos]
  have hk' : 0 ≤ k := by linarith
  refine ⟨h, ?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num)]
    have lt : 2 < exp 4 := by linarith [Real.add_one_le_exp 4]
    calc
      _ < _ := mul_lt_mul_of_pos_left lt (Real.exp_pos _)
      _ ≤ _ := by
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith [mul_le_mul_of_nonneg_right h₁ hk']
  · calc
      _ ≤ exp ((C+1)*k) * (exp 4 / exp (-C*k) * exp (-D*k + π)) := by
        gcongr
        linarith [Real.add_one_le_exp 4]
      _ ≤ _ := by
        rw [← Real.exp_sub, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        linarith [mul_le_mul_of_nonneg_right h₂ hk']

section
variable {U : Opens ℂ} {p : ℍ → U} {C D k : ℝ}

-- As in Portage.across; here with the same ratio used for Plank.disk.
private lemma Depths.twins (d : Depths C D k) {a b} (h : Straits U a b C k) :
    Twins U a b (-D*k + π) :=
  have h₁ := d.half.trans (half_lt_self (Real.exp_pos _))
  ⟨(closedBall_subset_ball h₁).trans h.ball_left,
    (closedBall_subset_ball h₁).trans h.ball_right,
    ((lt_div_iff₀' (by norm_num)).mp d.half).trans_le h.sep⟩

private lemma Depths.osc [Portage] [Plank] (d : Depths C D k) (hp : Fleet .hyp p)
    {X : Type*} [MetricSpace X] {f : ℍ → X}
    {m : ℝ} (lip : LipschitzWith (rate C k m) f)
    {z} (ball_z : ball (p z : ℂ) (exp (-C*k)) ⊆ (U : Set ℂ))
    (a : ℂ) (ha : a ∈ closedBall 0 (exp (-D*k + π))) :
    dist (f (window p z a)) (f z) ≤ √m * exp (-k) := by
  have clear : Clear p := Portage.clear hp.hol hp.cover
  have hol (w : ℂ) (hw : w ∈ ball 0 (exp (-C*k))) : HolAt (window p z) w := by
    apply Tile.hol
    rw [clear.source]
    rw [mem_ball, dist_zero_right] at hw
    exact (closedBall_subset_ball hw).trans ball_z
  have w := Plank.disk _ hol a (closedBall_subset_ball d.half ha)
    0 (mem_ball_self (by positivity))
  rw [clear.center] at w
  refine (lip.dist_le_mul _ _).trans ?_
  rw [rate, Real.coe_toNNReal _ (by positivity), mul_assoc]
  gcongr
  refine le_trans ?_ d.loss
  gcongr
  exact w.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp ha) (by positivity))

private lemma Depths.error (d : Depths C D k) (m : ℝ) (hm : 0 < m) :
    2 * (π / π) * (√m * exp (-k))^2 ≤ m * exp (-k) := by
  have h : 2 * exp (-k) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp k, d.big]
  rw [div_self Real.pi_ne_zero, mul_pow, Real.sq_sqrt hm.le]
  calc
    _ = m * exp (-k) * (2 * exp (-k)) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) h

end
end Deposit

/-- Applying Jacket with the arena tariff. -/
public lemma Jacket.band [Jacket.{1}] [ArenaPricing]
    {U : Opens ℂ} {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
    {p : T → U} {g : ConformalMetric U} [Digit] {A : Arena} [A.Spry]
    {X : Type} [Alphabet X] {ρ : deck p →* Equiv.Perm X} {f : T → A X}
    (hc : Coast g p) (hf : A.House g ρ f)
    (r : Roof p) (τ : deck r.b → Equiv.Perm X) (agr : ∀ γ, τ (r.ψ γ) = ρ γ)
    {x y : T} {l w D : ℝ} (hw : 0 < w) (tw : Twins U (p x) (p y) (l + w))
    (hd : ∀ z ∈ ({x,y} : Set T), ∀ a ∈ closedBall 0 (Real.exp (l + w)),
        dist (f (window p z a)) (f z) ≤ D) :
    r.tab (r.q x) (r.q y) l (fun γ => run (τ γ) (f x)) (fun γ => run (τ γ) (f y)) ≤
      A.price p f + 2 * (Real.pi / w) * D^2 := by
  have : Nonempty (A X) := ⟨f x⟩
  have tariff := ArenaPricing.tariff A X
  refine Jacket.bound (ρ := (loopRun A.S X).comp ρ) (f := f) hc tariff.valid
    (fun γ => tariff.symmetry (ρ γ))
    ⟨hf.eqv, hf.span⟩ r (loop_ker A.S ρ r τ agr) ?_ ?_ hw tw hd <;>
    intro γ <;> rw [agr] <;> rfl

namespace Deposit

open Real (exp)
open scoped Real

-- As with Kettle.cooling, a weak asymptotic bound is enough.
private lemma pays {k m J c : ℝ} (hk : 1 < k) (hm : 0 < m)
    (h : c ≤ J + m * exp (-k)) : Terms k (Real.log k)⁻¹ m J c := by
  refine ⟨h, ?_⟩
  intro ε fee
  have kp : 0 < k := lt_trans zero_lt_one hk
  calc
    _ ≤ (k^2 / 2 / m) * (J + m * exp (-k)) := by gcongr
    _ = (k^2 / 2 / m) * J + k * (k*exp (-k) / 2) := by field_simp
    _ ≤ ε*k*Real.log k + k * 1 := by
      gcongr
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (by norm_num), div_le_iff₀ (Real.exp_pos _)]
      linarith [Real.add_one_le_exp k]
    _ = _ := by
      have hlog := Real.log_pos hk
      field_simp

private lemma slack_ev (C : ℝ) {T : ℝ} (hT : 0 < T) :
    ∀ᶠ k in atTop, Slack C T k := by
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (T^2)] with k hk ht
  have kp : 0 < k := by linarith
  have kd := Real.add_one_le_exp k
  have eq (m : ℝ) : (rate C k m : ℝ) = exp (C*k) * √m * exp k := by
    rw [rate, Real.coe_toNNReal _ (by positivity), add_mul, one_mul, Real.exp_add]
    ring
  have native (m : ℝ) : exp (C*k) * √m ≤ (rate C k m : ℝ) := by
    rw [eq]
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  refine ⟨Real.toNNReal_le_iff_le_coe.mpr (by simpa using native 1), native, ?_, ?_⟩
  · intro m
    refine le_trans ?_ (native m)
    apply mul_le_of_le_one_right (by positivity)
    rw [div_le_iff₀ kp, one_mul, Real.sqrt_le_iff]
    exact ⟨kp.le, by nlinarith⟩
  · intro m
    rw [eq]
    have h₁ : T ≤ √k := by simpa [hT.le] using Real.sqrt_le_sqrt ht
    have h₂ : √(Real.log k) ≤ √k :=
      Real.sqrt_le_sqrt (by linarith [Real.log_le_sub_one_of_pos kp])
    gcongr
    calc
      _ ≤ √k * √k := by gcongr
      _ ≤ exp k := by rw [Real.mul_self_sqrt kp.le]; linarith

public theorem of_prerequisites [Jacket.{1}] [ArenaPricing] [Billing] [Portage] [Keel] [Plank] [Hull] :
    Deposit where
  bound := by
    have hd := tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
    refine ⟨_, hd, fun hk he => ?_, ?_⟩
    · simpa using he.add (hd.comp hk)
    intro C
    filter_upwards [depths_ev C] with D h
    filter_upwards [h] with k d
    have twin {U a b} (s : Straits U a b C k) : Twins U a b (-D*k) :=
      Portage.twins_mono (d.twins s) (le_add_of_nonneg_right Real.pi_pos.le)
    refine ⟨twin, ?_⟩
    intro _ U p A _ X _ _ ρ f hp eqv m hm lip x y s
    obtain ⟨g, hg⟩ := Keel.gown hp.toModel
    obtain ⟨hc, hf⟩ := fit_house hp hg eqv lip
    obtain ⟨c, inv⟩ := Billing.invoice hc.reg hc.hol hp.cap ρ (twin s) (f x) (f y)
    refine ⟨c, inv, pays (by linarith [d.big]) hm ?_⟩
    obtain ⟨r, τ, agr⟩ := Billing.roof hc.reg hc.hol hp.cap ρ
    rw [← inv.base.tab r τ agr]
    refine (Jacket.band hc hf r τ agr (D := √m * exp (-k)) Real.pi_pos (d.twins s) ?_).trans
      (add_le_add le_rfl (d.error m hm))
    rintro z (hz : z = x ∨ z = y)
    rcases hz with rfl | rfl
    · exact d.osc hp lip s.ball_left
    · exact d.osc hp lip s.ball_right
  slack := slack_ev
  pitch := by intro U p hp g hg X _ f L; exact hg.tension_every_iff hp.toModel
  house := by intro _ U p hp g hg A X ρ f eqv L lip; exact fit_house hp hg eqv lip
  straits sep h :=
    ⟨fun z hz => by_contra fun zn => (not_le_of_gt hz) (h z zn).1,
     fun z hz => by_contra fun zn => (not_le_of_gt hz) (h z zn).2, sep⟩

end Deposit

public theorem H6Bound.of_prerequisites [Deposit] : H6Bound where
  estimate C := by
    obtain ⟨δ, -, -, ev⟩ := Deposit.bound
    filter_upwards [ev C] with D hD
    filter_upwards [hD, Deposit.slack C zero_lt_one] with k hk slack
    refine ⟨hk.holes, ?_⟩
    intro _ U p A _ X _ _ ρ f hp eqv lip r τ agr x y h
    obtain ⟨c, inv, terms⟩ := hk.invoice hp eqv 1 one_pos (lip.weaken slack.basic) h
    exact inv.billed r τ agr (by simpa using terms.native)
  raw := by
    refine ⟨_, tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop, ?_⟩
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with k hk
    intro x y ε h
    simpa using (Deposit.pays (J := y) (c := x) hk zero_lt_one (by simpa)).raw ε

namespace Outlay

open MeasureTheory

-- Admissibility upstairs. Only metric input needed here is d contraction.
private lemma up_span
    {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [TopologicalSpace T] [ChartedSpace ℂ T]
    {b : T → S} (hb : Function.Surjective b)
    {g : ConformalMetric S} {h : ConformalMetric T}
    (d_le : ∀ x y, g.d (b x) (b y) ≤ h.d x y)
    {Y : Type*} [MetricSpace Y] {q : ℍ → T} (hq : Reg q) {F : T → Y}
    (hs : ∃ r : Depth S, r.Span g (b ∘ q) (F ∘ q)) :
    Admissible h (1 : deck (@id T) →* (Y ≃ᵢ Y)) F := by
  obtain ⟨r, hr⟩ := hs
  obtain ⟨z, hz⟩ := hb r.base
  let t : Depth T := ⟨z, r.C, r.pos, r.m, r.m_nonneg⟩
  refine ⟨(fun γ x => congrArg F (deck_act γ x)), t, (Depth.span_pre hq).mp ?_⟩
  intro x K hK
  have le : r.bound g (b (q x)) ≤ t.bound h (q x) := by
    unfold Depth.bound
    rw [← hz]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (add_nonneg zero_le_one (g.d_nonneg ..))
      (add_le_add_right (d_le ..) _) r.m_nonneg) r.pos.le
  filter_upwards [hr x K (le.trans_lt hK)] with u hu
  exact hu.trans (mul_le_mul_of_nonneg_left (d_le ..) ((t.bound_pos h _).trans hK).le)

public lemma reg_id {T : Type} [TopologicalSpace T] [T2Space T] [ConnectedSpace T] :
    Reg (@id T) := by
  refine ⟨inferInstance, Function.surjective_id, ?_, fun _ _ e => ⟨1, e⟩⟩
  intro x
  exact (Homeomorph.refl T).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun _ _ => Set.finite_singleton _)
    (Homeomorph.refl T).isLocalHomeomorph.isLocalHomeomorphOn x (Set.mem_univ _)

private lemma total [GridBounds.{1}] [Pearl.{1,1}]
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
    [MeasurableSpace T] [BorelSpace T]
    {h : ConformalMetric T} (hc : Coast h id) {Y : Type 1} [MetricSpace Y] [Space Y] [WSpace Y]
    [CompleteSpace Y] [DiskSpace Y] [PureSpace Y]
    {F : T → Y} (hf : Admissible h (1 : deck (@id T) →* (Y ≃ᵢ Y)) F)
    {B : Form Y} (hB : B.Valid) {d : ℕ} {c : ℝ} (eqn : c = B.J id F / d)
    (e : Y → Y) (w : WMap e) (hi : Isometry e) :
    Total h (e ∘ F) d c := by
  let t : deck (@id T) →* (Y ≃ᵢ Y) := 1
  have hg : Admissible h t (e ∘ F) :=
    ⟨(fun γ x => congrArg e (hf.eqv γ x)), hf.span.imp fun _ s => s.nonexp fun _ _ => (hi.dist_eq ..).le⟩
  refine ⟨hg, ?_⟩
  have solvent := GridBounds.solvent hc hg
  have m (D : Form Y) (γ) : D.MapsTo D (t γ) :=
    fun _ _ _ _ => .of_forall fun _ => rfl
  have fin : (Set.range t).Finite := Set.finite_range_const
  intro D hD
  refine ⟨solvent.hasBill D hD.toLocal (m D), solvent.bill D hD.toLocal (m D), ?_⟩
  rw [Pearl.similarity hc hB hD (m B) (m D) fin fin hf e w 1 zero_le_one
    (by simpa using hi.dist_eq) hg.eqv, one_pow, one_mul]
  exact eqn

public theorem of_prerequisites [GridBounds.{1}] [Pearl.{1,1}] [ArenaPricing] [Hull] [Hoist] [Keel] :
    Outlay where
  clearLabel := by
    intro S _ _ _ p X ρ r τ agr γ h
    have ke : r.ψ γ = 1 :=
      Hull.deck_ext r.b_reg ((r.q_equiv γ UpperHalfPlane.I).symm.trans (h _))
    rw [← agr, ke, ← r.ψ.map_one, agr, map_one]
  over := by
    intro S _ _ _ _ _ p hp _ A _ X _ ρ f g hg hf T _ _ _ _ _ _ b q hb hbc hfin hq comm
    have rp : Reg p := Hull.model_reg hp.toModel
    have := rp.base_connected
    have rq := Hull.reg_between rp hbc hq comm
    have eqp : b ∘ q = p := funext comm
    have bh := Hull.hol_cancel hb hbc.isLocalHomeomorph hq (eqp.symm ▸ hp.hol)
    have fin : FiniteHol b := ⟨hb, Hull.proper_cover hbc hfin, hfin⟩
    have pos := Hull.degree_pos fin
    have fleet : Fleet .hyp q :=
      ⟨⟨bh, rq.cover, rq.surj⟩, Hoist.cap_cover hb hbc hfin hp.cap, nofun⟩
    have : Nonempty (A X) := ⟨f UpperHalfPlane.I⟩

    -- As in Tight: deck invariance gives FactorsThrough.
    have descend
        (label : ∀ γ : deck p, (∀ x, q (γ.val x) = q x) →
          ∀ u : A X, run (ρ γ) u = u) : ∃ F, f = F ∘ q := by
      apply (Function.factorsThrough_iff f).mp
      intro x y e
      obtain ⟨γ, rfl⟩ := rq.transitive e
      let δ : deck p := ⟨γ.val, fun x =>
        (comm _).symm.trans ((congrArg b (deck_act γ x)).trans (comm x))⟩
      exact ((hf.eqv δ x).trans (label δ (deck_act γ) _)).symm
    refine ⟨fleet, pos, (fun k => descend fun γ e u => by rw [k γ e]; exact run_id _), descend, ?_⟩
    intro h hh
    have c : Coast h id := ⟨reg_id, contMDiff_id, Or.inr ⟨_, fleet, hh⟩⟩
    refine ⟨c, ?_⟩
    intro F e
    have adm : Admissible h (1 : deck (@id T) →* (A X ≃ᵢ A X)) F := by
      apply up_span (g := g) (Hull.surj fin) _ rq (by rw [eqp, ← e]; exact hf.span)
      exact fun x y => ENNReal.toReal_mono (h.ed_ne_top x y)
        ((Keel.fits_comp fleet.toModel hh hg hb eqp).ed_le hb ..)

    -- The same tariff on each surface; Glass.
    have tar := ArenaPricing.tariff A X
    have eqn : A.price p f = (A.tariff X).J id F / fiberDegree b := by
      have hc : Coast g p := ⟨rp, hp.hol, Or.inr ⟨_, hp, hg⟩⟩
      have base : Admissible g ((loopRun A.S X).comp ρ) f := ⟨hf.eqv, hf.span⟩
      exact (CoverCosts.Glass.descend rq.cover.isLocalHomeomorph rq.surj
        hbc.isLocalHomeomorph eqp.symm pos
        (fun x => by rw [← (hfin x).cast_ncard_eq, Hull.ncard_cover hbc])
        ((GridBounds.solvent hc base).hasBill _ tar.valid.toLocal (fun γ => tar.symmetry _))
        bh F e ((GridBounds.solvent c adm).hasBill _ tar.valid.toLocal
          (fun _ _ _ _ _ => .of_forall fun _ => rfl))).2

    -- Upstairs can change primitive (and coordinates).
    have all := total c adm tar.valid eqn
    -- Identity WMap as in Pay, Score.
    exact ⟨all id ⟨continuous_id, fun _ _ z => congrArg wCenter (ContinuousMap.ext z)⟩ isometry_id, all⟩

end Outlay

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
