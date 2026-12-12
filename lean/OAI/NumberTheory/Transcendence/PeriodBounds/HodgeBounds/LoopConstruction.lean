module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Balance
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CalibrationTransfer
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.LoopAccuracy
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.FrameBounds

/-!
# Spinning up a loop

Use the archimedean Cauchy operators in sprints too. This lets
us arrive at FilteredBounds using the same mechanism (Balance) as for
the deep seats. In sprints we may choose purely archimedean frames
per move, without matching the arithmetic. We use here the
option of normalized steps (as for K) too for H payout; no claim
of uniqueness. See also Brisk for the arithmetic sharp seat
(where indeed the classical choice is also used).
Outside TR.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration

open Filter SurfaceMetric Metric Equiv Matrix
open scoped Alphabet UpperHalfPlane Matrix.Norms.L2Operator

variable {U : TopologicalSpace.Opens ℂ} {p : ℍ → U} {D : ℝ} {x y : ℍ}

lemma Skip.page (h : Skip D p x y) :
    let a := (p x).val
    let b := (p y).val
    let s := ball b (8 * dist a b)
    ∃ g : ℂ → ℍ, ContinuousOn g s ∧ (∀ z ∈ s, (p (g z)).val = z) ∧ g a = x ∧ g b = y := by
  intro a b s
  have pos : 0 < dist a b := (Real.exp_pos _).trans_le h.sep
  rcases h.jump with
    ⟨_,g,c,onBall,e,f⟩ | ⟨_,g,c,onBall,f,e⟩
  · have sub : s ⊆ ball a (16 * dist a b) :=
      ball_subset_ball' (by rw [dist_comm b a]; linarith)
    exact ⟨_,c.mono sub,fun z hz => congrArg Prod.snd (onBall z (sub hz)), e, f⟩
  · have sub : s ⊆ ball b (16 * dist b a) :=
      ball_subset_ball (by rw [dist_comm b a]; linarith)
    exact ⟨_,c.mono sub,fun z hz => congrArg Prod.snd (onBall z (sub hz)), e, f⟩

lemma Skip.forward (h : Skip D p x y) (r : Roof p) :
    ∃ a, Jet.Edge r (r.q x) (r.q y) a ∧ closedBall (r.b (r.q y)).val a ⊆ U := by
  let d := dist (p x).val (p y).val
  have pos : 0 < d := (Real.exp_pos _).trans_le h.sep
  obtain ⟨g,c,right,e,f⟩ := h.page
  have lt : 4*d < 8*d := by linarith
  refine ⟨4*d,?_,?_⟩
  · rw [Jet.Edge,r.comm,r.comm]
    refine ⟨le_rfl,_,lt,r.q ∘ g,r.q_hol.continuous.comp_continuousOn c,
      fun z hz => ?_,congrArg _ e,congrArg _ f⟩
    rw [Function.comp_apply,r.comm,right z hz]
  rw [r.comm]
  intro z hz
  rw [← right z (closedBall_subset_ball lt hz)]
  exact (p _).2

lemma Skip.ball (h : Skip D p x y) :
    ball (p y).val (Real.exp (-D)) ⊆ U := by
  obtain ⟨g,_,right,_⟩ := h.page
  intro z hz
  rw [← right z (ball_subset_ball (by linarith [h.sep,Real.exp_pos (-D)]) hz)]
  exact (p _).2

lemma Skip.edges (h : Skip D p x y) {k : ℝ} (hk : 1 ≤ k) :
    Edges U (p x) (p y) D k := by
  have : 0 ≤ D := (norm_nonneg _).trans h.first
  have le : Real.exp (-D*k) ≤ Real.exp (-D) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact ⟨h.first,h.second,(ball_subset_ball le).trans h.symm.ball,
    (ball_subset_ball le).trans h.ball,le.trans h.sep⟩

variable [Digit] [OriginalSpaceLaws] {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
  {X Y : Type} [Alphabet X] [Alphabet Y] [AddCommGroup X] [AddCommGroup Y]

/-- One step up and one bound for the flick error, for every move of every
shortStepChain. The latter bound is not uniform (e.g. across the surface);
that is fine because exponential accuracy is sought only at fixed n, k. -/
def StepEstimate (D : ℝ) : Prop :=
  ∀ {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    {X Y : Type} [Alphabet X] [Alphabet Y] [AddCommGroup X] [AddCommGroup Y]
    (η : ℝ) {t : Therm} {ε : ℝ} {s v : F.A (X × Y)} {π},
    Step t F.k D ε s v π →
    ∃ A, Lane F η t D ε s v A ∧ ∀ᶠ R in atTop, ∀ n i, NearPermutation R (A n i) π

lemma kicks [Hoist] [Hull] (read : Jet.Anchorage)
    (exist : Jet.Harbors) (sq : Jet.SquareFrame) (short : Jet.EdgeShort) :
    ∀ᶠ D in atTop, StepEstimate D := by
  obtain ⟨c,lo,accuracy⟩ := ((eventually_ge_atTop 1).and (short 1 one_pos)).exists
  filter_upwards [eventually_ge_atTop (c:ℝ)] with D hi F _ _ X Y _ _ _ _ η t ε s v π step
  cases step with
  | last h =>
    exact ⟨_, .last h, (eventually_ge_atTop 0).mono fun _ hr _ _ => flick_exact rfl hr⟩
  | @oval U p ρ f x y o skip =>
    obtain ⟨r,τ,hτ⟩ := blanket o.fleet ρ
    obtain ⟨u⟩ := Jet.pier_exists read exist sq o.finite r
    obtain ⟨a,edge,mem⟩ := skip.forward r
    obtain ⟨C,_,fast⟩ := accuracy u.badge
      (K := {((r.b (r.q y)).val,a)}) isCompact_singleton
      (by rintro _ rfl; exact mem)
    let ρ' n i : deck r.b →* Perm (JointRegisters F X Y n i) :=
      MonoidHom.comp
        { toFun := fun π => AnnularComparison.pageBoth (pageLen F.B n) π i
          map_one' := rfl
          map_mul' := fun _ _ => rfl } τ
    let A : LoopOperators F η X Y := fun n i =>
      Lift.step r (parts F η n i) (c * parts F η n i) true (r.q x) (r.q y)
        (u.row (ρ' n i)) (u.col (ρ' n i))
    refine ⟨A,.step o (skip.edges F.k_one)
      ⟨r, τ, hτ, fun n =>
        ⟨c, lo, hi, u.badge, true, _, _, tendsto_const_nhds, tendsto_const_nhds,
          .of_forall fun i => ⟨_,_,_,_,_,u.covers (ρ' n i),rfl⟩⟩⟩,?_⟩
    filter_upwards [eventually_ge_atTop C] with R le n i
    exact flick_one ((fast rfl edge true (by simp) (u.covers (ρ' n i)) _).trans
      (mul_le_mul_of_nonneg_right le (Real.exp_pos _).le))

variable {t : Therm} {ε : ℝ} {L : ℕ} {s v : F.A (X × Y)} {π : Perm (X × Y)}

lemma spin (kick : StepEstimate D) (η : ℝ) (h : BoundedStepChain t F.k D ε L s v π) :
    ∃ A, Trail (Lane F η t D ε) L s v A ∧
      ∀ᶠ R in atTop, ∀ n i, PermutationAccuracy R L π (A n i) := by
  induction h with
  | refl => exact ⟨_,.refl ..,.of_forall fun _ _ _ => Trail.refl ..⟩
  | @tail len _ _ _ a b _ step ih =>
    obtain ⟨_,g,f⟩ := ih
    obtain ⟨_,l,v⟩ := kick η step
    refine ⟨_,g.tail l,?_⟩
    filter_upwards [f,v] with R u w n i
    refine Trail.tail (u n i) ?_
    rw [mul_inv_cancel_right]
    exact w n i

open AnnularComparison Arena

def NegativeDrift : Prop :=
  ∀ (F : ThermalInput), 1 < F.k → ∀ η, 0 < η → ∀ n (w : ℝ),
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in F.b.U, w - parts F η n i ≤ -c / F.b.t i

def hum {F : ThermalInput} {η : ℝ} (loops : Bool → LoopOperators F η X Y) : AverageRule F η X Y :=
  fun n i => render 1 (fun rev => loops rev n i)

lemma fastLoops (negativeDrift : NegativeDrift) (err : Jet.LoopError)
    (kick : StepEstimate D) {η : ℝ} (hk : 1 < F.k) (pos : 0 < η)
    (h : BoundedStepChain t F.k D ε L s s π) :
    ∃ loops, (∀ rev, Trail (Lane F η t D ε) L s s (loops rev)) ∧
      ∀ n, ∃ p, Paint F n (F.mode η n) p (fun σ => σ = π ∨ σ = π⁻¹) ∧
        Accurate F _ (fun i => (hum loops n i).val) p := by
  let pair := fun rev : Bool => cond rev π⁻¹ π
  have paths rev : BoundedStepChain t F.k D ε L s s (pair rev) := by
    cases rev
    · exact h
    · exact BoundedStepChain.reverse h
  choose loops lanes permutationAccuracy using fun rev => spin kick η (paths rev)
  obtain ⟨R,hR,c⟩ := ((eventually_ge_atTop 0).and (eventually_all.mpr permutationAccuracy)).exists
  obtain ⟨S,hS,pr⟩ := precision_exists err L hR
  refine ⟨loops, lanes, fun n => ⟨_,
    paint_sector n (F.singleMode η n) pair
      (by rintro (_|_); exact .inl rfl; exact .inr rfl),?_⟩⟩
  obtain ⟨d,hd,ok⟩ := negativeDrift F hk η pos n (Real.log S)
  refine ⟨d,hd,?_⟩
  filter_upwards [ok] with i hi
  refine le_trans ?_ (Real.exp_le_exp.mpr hi)
  rw [sub_eq_add_neg (Real.log S), Real.exp_add, Real.exp_log hS, hum, render_one]
  exact (pr (p := pair) rfl (fun rev => c rev n i)).1

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration
