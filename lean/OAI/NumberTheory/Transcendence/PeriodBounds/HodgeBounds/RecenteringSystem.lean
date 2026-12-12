module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Balance
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ReturnMetric
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ActualCosts
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.PermutationTrace
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.SpacePurity

/-!
# RecenteringSystem

Distances and Dirichlet fees at separate-page casts
for the balance calibration argument (internal, outside CR/TR).
Composes the H6 bill, recenter, and picture. Then a quantitative
lemma: small through-index leakage + rapid cast control imply
both through-index loop rigidity and short-phase rigidity.
Assembly step for `BalanceClaim`.

Consolidating the Listener and Fee core argument as developed here
and in DownbeatProof (including moving code from there; credits there).
The former `nibTab_lim` superseded here by `short_paid`
(including the limit within).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration

open Filter _root_.Topology Equiv SurfaceMetric Arena OAI.NumberTheory.Transcendence.Schanuel Circuit CAT Presentation
open scoped UpperHalfPlane Alphabet

section
variable [Digit] {F : ThermalInput}
    {X Y : Type} [Alphabet X] [Alphabet Y]

abbrev twin (F : ThermalInput) (n : ℕ) (π : Perm (X × Y)) :=
  AnnularComparison.pageBoth (pageLen F.B n) π

abbrev penNib (F : ThermalInput) (n : ℕ) (π : Perm (X × Y)) :
    JointRegisters F X Y n ⇝ JointRegisters F X Y n := AdmissibleGate.perm (twin F n π)

abbrev tear (F : ThermalInput) (n : ℕ) (X Y : Type) [Alphabet X] [Alphabet Y] :=
  invG (F.zipG n X Y)

lemma tear_gate (π : Perm (X × Y)) (n : ℕ) :
    tear F n X Y ⨟ penNib F n π = F.mapG n π ⨟ tear F n X Y := by
  unfold tear penNib ThermalInput.zipG ThermalInput.mapG
  rw [AdmissibleGate.PermTrace.perm_invG, AdmissibleGate.PermTrace.perm_seq, AdmissibleGate.PermTrace.perm_seq]
  rfl

variable [OriginalSpaceLaws] [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)] (r : F.SynchronizedShift F.A)

open Upbeat

section
variable {r}
    {x y : r.G (X × Y)}
    {p q : ∀ c : r.Listener, AuxiliaryCompletion F.C F.Bin (Upbeat.floor F X Y c.n)}

private lemma voiced (live : Lives r x p) :
    ∃ v, r.season.Plays x v ∧
      (∀ c, run (tear F c.n X Y) (v c).val = p c) ∧
      (∀ c π, run (tear F c.n X Y) (run (F.mapG c.n π) (v c)).val =
         run (dance F c.n π) (p c)) := by
  obtain ⟨v,plays,eq⟩ := live
  have t c : run (tear F c.n X Y) (v c).val = p c := by
    rw [eq]
    exact run_inv ..
  refine ⟨v,plays,t,fun c π => ?_⟩
  rw [← t, ← run_seq, tear_gate, run_seq]
  rfl

lemma cheap_ev {π : Perm (X × Y)} {e : ℝ}
    (h : dist (run π x) y < e * √(Real.log F.k)) (px : Lives r x p) (qy : Lives r y q) :
    ∀ᶠ c in r.season.L,
      dist (run (dance F c.n π) (p c)) (q c) < e * uMac F.k c.n := by
  obtain ⟨v,vx,_,s⟩ := voiced px
  obtain ⟨w,wy,t,_⟩ := voiced qy
  filter_upwards [(r.promises.dist_lim (r.promises.gate π vx) wy).eventually (gt_mem_nhds h)]
    with c hc
  rw [← s, ← t, dist_run, F.mac_unit, mul_comm (F.unit _), ← mul_assoc]
  exact (div_lt_iff₀ (F.unit_pos c.n)).mp hc

variable {e : ℝ}
lemma short_paid [Portage] [TabIsometry.{1,1}]
    {U : TopologicalSpace.Opens ℂ} {f : ℍ → U} {R : Roof f} {a b : R.T} {l : ℝ}
    {π τ : deck R.b → Perm (X × Y)}
    (tw : Twins U (R.b a) (R.b b) l)
    (h : F.k^2/2 * R.tab a b l (fun γ => run (π γ) x) (fun γ => run (τ γ) y)
      < e*F.k*Real.log F.k) :
    Paid r R a b l π τ x y e := by
  refine ⟨h,fun p q px qy => ?_⟩
  obtain ⟨v,vx,_,s⟩ := voiced px
  obtain ⟨w,wy,_,t⟩ := voiced qy
  let A c γ := run (F.mapG c.n (π γ)) (v c)
  let B c γ := run (F.mapG c.n (τ γ)) (w c)
  have lim : Tendsto (fun c => R.tab a b l (A c) (B c) / F.unit c.n ^ 2)
      r.season.L (𝓝 (R.tab a b l (fun γ => run (π γ) x) (fun γ => run (τ γ) y))) := by
    unfold Roof.tab
    refine (Tendsto.div_const ((r.promises.picture _).fee_lim ((Portage.clean R).duo_legal tw)
      (a := fun c => Sum.elim (A c) (B c)) ?_) _).congr (fun c => div_right_comm ..)
    rintro (γ|γ)
    · exact r.promises.gate _ vx
    · exact r.promises.gate _ wy
  filter_upwards [(lim.const_mul _).eventually (gt_mem_nhds h)] with c hc
  simp only [← s, ← t]
  refine (TabIsometry.map R tw ((PreservesInterpolation.wMap_run (tear F c.n X Y)).comp CoreState.wMap_val)
    ((isometry_run _).comp CoreState.isometry_val) (A c) (B c)).trans_lt ?_
  refine Eq.trans_lt ?_ (mul_lt_mul_of_pos_left hc (by positivity))
  rw [← mul_assoc, ← mul_div_assoc _ (F.k ^ 2), ← F.unit_sq,
    mul_div_cancel₀ _ (pow_ne_zero _ (F.unit_pos _).ne')]

end

lemma duo_lives (x : r.G (X × Y)) : Lives r x (fun c => duo c x) :=
  ⟨_,r.season.plays_act x, fun _ => (run_inv' _ _).symm⟩

lemma duo_ev (π : Perm (X × Y)) {x y : r.G (X × Y)} {δ : ℝ}
    (h : dist (run π x) y < δ * √(Real.log F.k)) :
    ∀ᶠ c in r.season.L, dist (run (penNib F c.n π) (duo c x)) (duo c y) ≤ δ * uMac F.k c.n := by
  exact (cheap_ev h (duo_lives r x) (duo_lives r y)).mono fun _ hc => hc.le

variable {U : TopologicalSpace.Opens ℂ} {p : ℍ → U}

abbrev nibTab (R : Roof p) (a b : R.T) (l : ℝ) (τ : deck R.b → Perm (X × Y))
    {n : ℕ} (x y : AuxiliaryCompletion F.C F.Bin (JointRegisters F X Y n)) :=
  R.tab a b l (fun γ => run (penNib F n (τ γ)) x) (fun γ => run (penNib F n (τ γ)) y)

def ExponentialSlack (k ε : ℝ) : Prop :=
  ∀ x y, y ≤ ε * (Real.log k / k) → x ≤ y + Real.exp (-k) →
    k^2 / 2 * x < 2*ε * k * Real.log k

omit [Digit] [OriginalSpaceLaws] in
theorem drying [H6Bound] :
    ∃ rate : ℝ → ℝ, Tendsto rate atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, ∀ ε, 0 < ε → rate k ≤ ε → ExponentialSlack k ε := by
  obtain ⟨rate,lim,raw⟩ := H6Bound.raw
  refine ⟨rate,lim,?_⟩
  filter_upwards [raw, eventually_gt_atTop 1] with k h hk ε he hr x y hy hx
  have : 0 < k := by linarith
  refine (h x y (ε/2) hx ?_).trans_lt
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by linarith) this) (Real.log_pos hk))
  refine (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ k^2 / 2)).trans_eq ?_
  field_simp

variable [AddCommGroup X] [AddCommGroup Y] [Facts] {t : Therm} {J D : ℝ}

lemma last_gap {x y : F.A (X × Y)} {π} (hl : Last t D x y π) (hJ : 0 ≤ J)
    {δ} (h : D < δ * √(Real.log F.k)) :
    dist (run π (debut r.G t J x)) (debut r.G t J y) < δ * √(Real.log F.k) := by
  rw [← debut_run r.G hJ hl.capsX ⟨π, hl.sum⟩, debut_dist]
  · exact hl.dist_le.trans_lt h
  · exact hJ
  · exact hl.capsX.run _
  · exact hl.capsY

lemma launch_last {x y : F.A (X × Y)} {π} (hl : Last t D x y π) (hJ : 0 ≤ J)
    {δ} (h : D < δ * √(Real.log F.k)) :
    ∀ᶠ c in r.season.L,
      dist (run (penNib F c.n π) (duo c (debut r.G t J x))) (duo c (debut r.G t J y)) ≤
      δ * uMac F.k c.n := by
  exact duo_ev r _ (last_gap r hl hJ h)

theorem launch_cost [F.A.Spry]
    {D' ε : ℝ} (h : H6 D D' F.k) (hd : ExponentialSlack F.k ε) (hJ : 0 ≤ J)
    {ρ} {f : ℍ → F.A (X × Y)} (o : Oval t F.k D ε p ρ f)
    {a b : ℍ} (d : Edges U (p a) (p b) D F.k)
    (R : Roof p) (τ : deck R.b → Perm (X × Y)) (agr : ∀ γ, τ (R.ψ γ) = ρ γ) :
    Twins U (R.b (R.q a)) (R.b (R.q b)) (-D'*F.k) ∧
    F.k ^ 2 / 2 * R.tab (R.q a) (R.q b) (-D'*F.k)
      (fun γ => run (τ γ) (debut r.G t J (f a)))
      (fun γ => run (τ γ) (debut r.G t J (f b))) <
      2*ε * F.k * Real.log F.k := by
  have str : Straits U (p a) (p b) D F.k := ⟨d.ball_left, d.ball_right, d.sep⟩
  have tw : Twins U (R.b (R.q a)) (R.b (R.q b)) (-D'*F.k) := by
    rw [R.comm,R.comm]
    exact h.twins str
  have hadd γ x y : τ γ (x+y) = τ γ x + τ γ y := by
    obtain ⟨γ,rfl⟩ := R.ψ_surj γ
    rw [agr, o.sum]
  have fee := (h.billed o.fleet o.eqv o.lip R τ agr str).recost r.G r.w.fisc hadd _ _
    (debut_caps hJ (o.caps a)) (debut_caps hJ (o.caps b))
  exact ⟨tw, hd _ _ o.price fee⟩

theorem launch_tab [Portage] [TabIsometry.{1,1}] [F.A.Spry]
    {D' ε : ℝ} (h : H6 D D' F.k) (hd : ExponentialSlack F.k ε) (hJ : 0 ≤ J)
    {ρ} {f : ℍ → F.A (X × Y)} (o : Oval t F.k D ε p ρ f)
    {a b : ℍ} (d : Edges U (p a) (p b) D F.k)
    (R : Roof p) (τ : deck R.b → Perm (X × Y)) (agr : ∀ γ, τ (R.ψ γ) = ρ γ) :
    ∀ᶠ c in r.season.L,
      nibTab R (R.q a) (R.q b) (-D' * F.k) τ
        (duo c (debut r.G t J (f a))) (duo c (debut r.G t J (f b))) ≤
      2 ^ c.n * (2*ε * F.k * Real.log F.k) := by
  obtain ⟨tw,p⟩ := launch_cost r h hd hJ o d R τ agr
  exact ((short_paid tw p).2 _ _ (duo_lives r _) (duo_lives r _)).mono fun _ q => q.le

end

open ShiftedLattice SurfaceEnergy.JetCost
attribute [local instance] clipTail clipMassTail

section
variable [Digit] [OriginalSpaceLaws] (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]

def InitialDecayBound (t : Therm) (R C e : ℝ) : Prop :=
  ∀ {X} [Alphabet X] [AddCommGroup X], width X ≤ 2*R * Real.log F.k →
  ∀ J, 0 ≤ J → J ≤ R →
  ∀ x : F.A X, Caps t.l t.u x → ∀ r : F.SynchronizedShift F.A,
    ∀ᶠ c in r.season.L, Rapid (c.act (debut r.G t J x)).val (AuxiliaryCompletion.o F.C F.Bin _)
      (C * uMac F.k c.n) (e * uMac F.k c.n)

def EdgeTransfer (D D' η δ e : ℝ) : Prop :=
  ∀ {X Y} [Alphabet X] [Alphabet Y] {U : TopologicalSpace.Opens ℂ} {p : ℍ → U},
  (SetLike.coe U)ᶜ.Finite → 2 ≤ (SetLike.coe U)ᶜ.ncard → Fleet .hyp p →
  ∀ (R : Roof p) (τ : deck R.b →* Perm (X × Y)) (a b : R.T),
  Edges U (R.b a) (R.b b) D F.k →
  ∀ {n} (m : ℕ), 1 ≤ m → (m : ℝ) ≤ D →
  ∀ M, Lift.Written F.C.mood (JointRegisters F X Y n) R a b (parts F η n) m
    (fun γ => twin F n (τ γ)) M →
  ∀ x y : AuxiliaryCompletion F.C F.Bin (JointRegisters F X Y n),
    nibTab R a b (-D'*F.k) τ x y ≤ 2^n * (2*(δ*η) * F.k * Real.log F.k) →
      Lit (F.singleMode η n) x y M (e * uMac F.k n)

end

def InitialBoundLaw : Prop :=
  ∀ [Digit] [OriginalSpaceLaws] (t : Therm) (R : ℝ),
    ∃ C > 0, ∀ e > 0, ∀ᶠ k in atTop,
      ∀ (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)] [F.MatchedTemperature], F.k = k →
        InitialDecayBound F t R C e

def EdgeTransferLaw : Prop :=
  ∀ [Digit] [OriginalSpaceLaws] (D : ℝ), ∀ᶠ D' in atTop,
  ∀ e > 0, ∃ δ > 0, δ ≤ e ∧ ∀ᶠ k in atTop,
    ∀ (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)] [F.MatchedTemperature], F.k = k →
    ∀ η, 0 < η → η ≤ δ → EdgeTransfer F D D' η δ e

variable [Digit] [OriginalSpaceLaws]
    {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    {X Y : Type} [Alphabet X] [Alphabet Y] [AddCommGroup X] [AddCommGroup Y]
    {t : Therm} {D η δ e J : ℝ}

structure GateConditions (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)] (D η δ e : ℝ) : Prop where
  amp : Amp (F.b.env F.side F.price)
  leakageLaw : LeakageLaw (F.b.env F.side F.price)
  size : 1 < F.k
  column : D < e * √(Real.log F.k)
  heat : ∃ D', H6 D D' F.k ∧ EdgeTransfer F D D' η δ e
  exponentialSlack : ExponentialSlack F.k (δ*η)

variable [Portage] [TabIsometry.{1,1}] [Facts]

theorem fire_step (h : GateConditions F D η δ e) (r : F.SynchronizedShift F.A) (hJ : 0 ≤ J)
    {x y : F.A (X × Y)} {A} (l : Lane F η t D (δ*η) x y A) :
    ∀ᶠ c : r.Listener in r.season.L,
      Lit (F.singleMode η c.n) (duo c (debut r.G t J x)) (duo c (debut r.G t J y))
        (A c.n) (e * uMac F.k c.n) := by
  cases l with
  | @last x y π hl =>
    filter_upwards [launch_last r hl hJ h.column] with c hc
    exact (lit_perm (x := duo c (debut r.G t J x)) (y := duo c (debut r.G t J y))
      h.amp (F.singleMode η c.n) (twin F c.n π)).mono hc
  | @step U p a b _ _ _ o d l =>
    obtain ⟨D',top,tip⟩ := h.heat
    obtain ⟨R,τ,agr,w⟩ := l
    filter_upwards [launch_tab r top h.exponentialSlack hJ o d R τ agr] with c hc
    obtain ⟨m,h₀,h₁,hm⟩ := w c.n
    exact tip o.finite o.two o.fleet R τ (R.q a) (R.q b) (by rwa [R.comm,R.comm])
      m h₀ h₁ _ hm _ _ hc

theorem fire_trail (h : GateConditions F D η δ e) (r : F.SynchronizedShift F.A) (hJ : 0 ≤ J)
    {L : ℕ} {x y : F.A (X × Y)} {A} (l : Trail (Lane F η t D (δ*η)) L x y A) :
    ∀ᶠ c : r.Listener in r.season.L,
      matchbox (F.singleMode η c.n) (e * uMac F.k c.n) L
        (duo c (debut r.G t J x)) (duo c (debut r.G t J y)) (A c.n) := by
  induction l with
  | refl => exact Eventually.of_forall (fun _ => Trail.refl ..)
  | tail _ l ih =>
    filter_upwards [ih, fire_step h r hJ l] with c path edge
    exact path.tail edge

theorem fire_tip (h : GateConditions F D η δ e) (r : F.SynchronizedShift F.A) (hJ : 0 ≤ J)
    (he : 0 ≤ e) (σ : Perm X)
    {L : ℕ} {x : F.A (X × Y)} {A} (l : Trail (Lane F η t D (δ*η)) L x x A) :
    ∀ᶠ c : r.Listener in r.season.L,
      let y := run (penNib F c.n (lead σ)) (duo c (debut r.G t J x))
      Lit (F.singleMode η c.n) y y (fun i => backbeat σ (A c.n i)) (L * (e * uMac F.k c.n)) := by
  filter_upwards [fire_trail h r hJ l] with c hc
  have lit := fuse (mul_nonneg he (uMac_pos h.size _).le) h.amp hc
  exact Lit.move h.leakageLaw lit (twin F c.n (lead σ)) (twin F c.n (lead σ))

theorem GateConditions.balance (h : GateConditions F D η δ e) {R C} (quench : InitialDecayBound F t R C e)
    {L : ℕ} {ε} (safe : Buffer L C (ε / 3) e) (hδ : δ ≤ e) :
    Balance F t L D R ε δ η := by
  intro X Y _ _ _ _ wX wY J hJ hj x cap loops l σ g eq r
  have w : width (X × Y) ≤ 2*R * Real.log F.k := by
    rw [width_prod]; linarith
  let v := debut r.G t J x
  let π : Perm (X × Y) := lead σ
  have he : 0 < ε / 3 := safe.pos.trans_le safe.le
  have eq0 : dist (run π v) (run π v) < ε / 3 * √(Real.log F.k) := by
    rw [dist_self]
    exact mul_pos he (Real.sqrt_pos.mpr (Real.log_pos h.size))
  filter_upwards [fire_tip h r hJ safe.pos.le σ (l false),
    fire_tip h r hJ safe.pos.le σ (l true), quench w _ hJ hj _ cap r, duo_ev r π eq0]
    with c lit lit' tail gap u hu base
  let y := run (penNib F c.n π) (duo c v)
  have rapid : Rapid y (AuxiliaryCompletion.o F.C F.Bin _) (C * uMac F.k c.n) (e * uMac F.k c.n) := by
    have v := (tail.run (tear F c.n X Y)).run (penNib F c.n π)
    unfold tear ThermalInput.zipG penNib at v
    rw [AdmissibleGate.PermTrace.perm_invG, AuxiliaryCompletion.perm_origin, AuxiliaryCompletion.perm_origin] at v
    exact v
  have hm := (uMac_pos h.size c.n).le
  let z := y ⊠ AuxiliaryCompletion.o F.C F.Bin (F.mode η c.n)
  have move : dist z (run u z) ≤ ε / 3 * uMac F.k c.n := by
    refine Buffer.returnEstimate h.amp safe hm rapid lit lit' u ?_ ?_
    · filter_upwards [hu, eq c.n] with i hi hi'
      exact hi.trans (congrArg Units.val hi')
    · change dist (AuxiliaryCompletion.o F.C F.Bin _) (run u (AuxiliaryCompletion.o F.C F.Bin _)) ≤ _
      rw [← AuxiliaryCompletion.put_hallO, ← AuxiliaryCompletion.put_run, AuxiliaryCompletion.dist_put]
      exact base.trans (mul_le_mul_of_nonneg_right hδ hm)
  unfold Frozen
  refine (dist_triangle4 _ z (run u z) _).trans ?_
  unfold z
  rw [dist_run, dist_pack_right, dist_pack_right, dist_comm _ y]
  exact ((add_le_add (add_le_add gap move) gap).trans_eq (by ring))

omit [Digit] [OriginalSpaceLaws] in
theorem balance_holds [H6Bound]
    (amp : Amplification) (leakageLaw : DoubleLeakage) (red : EdgeTransferLaw) (initialDecay : InitialBoundLaw) :
    BalanceClaim := by
  intro digit vit t L D R
  obtain ⟨_,_,_,amp⟩ := amp
  obtain ⟨_,_,_,leakageLaw⟩ := leakageLaw
  obtain ⟨C,hC,initialDecay⟩ := initialDecay t R
  obtain ⟨D',top,red⟩ := ((H6Bound.estimate D).and (red D)).exists
  obtain ⟨rate,hr,hd⟩ := drying
  refine ⟨rate,hr,fun ε hε => ?_⟩
  obtain ⟨e,safe⟩ := buffer L hC (show 0 < ε / 3 by positivity)
  obtain ⟨δ,hδ,small,red⟩ := red e safe.pos
  refine ⟨δ,hδ,?_⟩
  have : ∀ᶠ k in atTop, D < e * √(Real.log k) :=
    ((Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).const_mul_atTop safe.pos).eventually
      (eventually_gt_atTop D)
  filter_upwards [top, hd, red, initialDecay e safe.pos, eventually_gt_atTop 1, this]
    with k top dry red initialDecay hk large F _ _ _ rfl η hη sm hr
  have hot : GateConditions F D η δ e :=
    ⟨amp _, leakageLaw _, hk, large, ⟨D',top,red F rfl _ hη sm⟩, dry _ (by positivity) hr⟩
  intro X Y _ _ _ _ wX wY
  exact hot.balance (t := t) (R := R) (initialDecay F rfl) safe small wX wY

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration
