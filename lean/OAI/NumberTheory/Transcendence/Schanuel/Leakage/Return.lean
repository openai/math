module
public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Contraction
public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.BoundaryMean

/-!
# Leakage: the return step

Use finite menu success to pass inner estimates to outer estimates,
for either side of the blueprint. Costs do not depend on how many masks
in the menu. This permits arbitrarily small errors in geometric realizations.

-/

@[expose] public section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open CAT Circuit Presentation Filter Matrix Metric Set
open scoped Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι}

namespace CauchyEstimate

open Real (exp)

variable {V : ThermalReg w} {D : ι → ℕ}
variable {η H : ℝ}

local notation "M" => mode w D

variable {band : ∀ i, Band (V i)} {menu : Bool → Finset (Mask V)}
variable {target : ∀ i, ModeMat (V i) (D i)}
variable (blue : AnalyticData V D band η H menu target)

/-- For an array of outer samples, a simultaneous choice of return disks. -/
structure Tour (b : Bool) (v : ∀ i, Fin (D i) → ℂ) where
  p : ∀ i, Fin (D i) → ↥(menu b)
  disk : ∀ i, Fin (D i) → ℂ → ModeRow (V i) (D i)
  returns : ∀ᶠ i in w.U, ∀ k, Return i (band i) H (blue.g i) (blue.F i)
    b (v i k) (p i k).val (disk i k)

variable {b : Bool} {v : ∀ i, Fin (D i) → ℂ}

theorem tour (b : Bool) (hv : ∀ᶠ i in w.U, ∀ k, ‖v i k‖ = 1) :
    Nonempty (Tour blue b v) := by
  have : Nonempty ↥(menu b) := by
    obtain ⟨i,hi⟩ := blue.spec.exists
    obtain ⟨m,hm,_⟩ := hi.returns b 1 (by simp)
    exact ⟨⟨m,hm⟩⟩
  obtain ⟨s,hs,ex⟩ := eventually_iff_exists_mem.mp (blue.spec.and hv)
  have h : ∀ i ∈ s, ∀ k, ∃ m : ↥(menu b), ∃ d, Return i (band i) H (blue.g i) (blue.F i)
      b (v i k) m.val d := by
    intro i hi k
    obtain ⟨m,hm,h⟩ := (ex i hi).1.returns b _ ((ex i hi).2 k)
    exact ⟨⟨m,hm⟩,h⟩
  choose! p d hd using h
  exact ⟨⟨p,d,mem_of_superset hs hd⟩⟩

namespace Tour
variable {blue} (r : Tour blue b v)

def stack (i : ι) (z : ℂ) : ModeMat (V i) (D i) :=
  rows (fun k => r.disk i k z)

theorem analytic :
    ∀ᶠ i in w.U, AnalyticOnNhd ℂ (r.stack i) (closedBall 0 1) :=
  r.returns.mono fun _ hi => analytic_rows fun k => (hi k).calm.analytic

theorem bound (tune : Tuned w D η H) (t : ι → ℂ) (ht : ∀ i, ‖t i‖ ≤ 1) :
    Bound w (fun i => r.stack i (t i)) 0 :=
  array_bound tune _ zero_le_one
    (r.returns.mono fun i hi k => (hi k).calm.norm_le _ (ht i))

variable [∀ i, NeZero (D i)]

def bad (z : Circle) : ∀ i, Finset (Fin (D i)) :=
  fails («M» := M) Subtype.val r.p z

theorem mem_bad (z : Circle) (i : ι) (k) :
    k ∈ r.bad z i ↔ z ∉ (r.p i k).val.good :=
  Failure.mem_badRows («M» := M) r.p _ z i k

/-- On failed rows, use the dummy inner sample `0`, recording an additive discrepancy. -/
def delta (z : Circle) (t : ι → Circle) (i : ι) (k : Fin (D i)) :=
  if k ∈ r.bad z i then r.disk i k (t i) - blue.g i 0 else 0

theorem delta_est (z : Circle) (t : ι → Circle) :
    ∀ᶠ i in w.U, ∀ k, ‖r.delta z t i k‖ ≤ 2 ∧ InRow (band i) (r.delta z t i k) := by
  filter_upwards [r.returns, blue.spec] with i hi he k
  unfold delta
  split
  · exact ⟨(norm_sub_le ..).trans (by
      rw [show (2:ℝ) = 1+1 by norm_num]
      exact add_le_add ((hi k).calm.norm_le _ (by simp))
        (he.source_calm.norm_le _ (by simp))),
      ((hi k).band _).sub (he.band _ (by simp))⟩
  · exact ⟨by simp, fun _ => (band i).zero_mem⟩

/-- Each aligned row matches an inner evaluation up to
the failed-row discrepancy and a scalar ribbon. -/
theorem match_rows (z : Circle) (t : ι → Circle) (ht : Tendsto t w.U (𝓝 z)) :
    ∀ᶠ i in w.U, ∀ k, ∃ u : ℂ, ‖u‖ ≤ exp (-H) ∧ ∃ c,
      (route (r.p i k).val z i).symm.pmat ℂ * r.disk i k (t i) =
        blue.g i u + r.delta z t i k + ribbon (V i) c := by
  have hp : ∀ᶠ i in w.U, ∀ j : ↥(menu b), z ∈ j.val.good →
      t i ∈ j.val.good ∧ j.val.perm (t i) = j.val.perm z := by
    rw [eventually_all]
    intro j
    by_cases h : z ∈ j.val.good
    · exact (ht.eventually (j.val.locally_eq z h)).mono (fun _ e _ => e)
    · simp [h]
  filter_upwards [hp,r.returns] with i he hi k
  unfold route delta
  by_cases h : z ∈ (r.p i k).val.good
  · have hk : k ∉ r.bad z i := by rwa [mem_bad, not_not]
    obtain ⟨hg,hp'⟩ := he _ h
    obtain ⟨u,c,hu,_,e⟩ := (hi k).good _ hg
    refine ⟨u,hu,c,?_⟩
    rw [ite_eq_left h, ite_eq_right hk, add_zero, e, ← Matrix.mul_assoc, hp',
      Equiv.pmat_symm_mul, Matrix.one_mul]
  · refine ⟨0, by simp [Real.exp_nonneg], fun _ => 0, ?_⟩
    have hz : ribbon (V i) (fun _ : Fin (D i) => 0) = 0 :=
      Matrix.ext fun _ _ => zero_mul _
    rw [ite_eq_right h, ite_eq_left ((r.mem_bad z i k).mpr h), hz, add_zero, add_sub_cancel,
      Equiv.refl_symm, Equiv.pmat_refl, Matrix.one_mul]

def errors (z : Circle) (t : ι → Circle) : PostMat (M ◇ V) :=
  fun i => rows (r.delta z t i)

def dock (z : Circle) (t : ι → Circle) : PostMat (M ◇ V) :=
  align Subtype.val r.p z (fun i => r.stack i (t i))

theorem matching (z : Circle) (t : ι → Circle) (ht : Tendsto t w.U (𝓝 z)) :
    ∃ u : ∀ i, Fin (D i) → ℂ, ∀ᶠ i in w.U, (∀ k, ‖u i k‖ ≤ exp (-H)) ∧
      ∃ c : Matrix (Fin (D i)) (Fin (D i)) ℂ,
        r.dock z t i = samples blue.g u i + r.errors z t i +
          c ⊗ₖ (1 : Matrix (V i) (V i) ℂ) := by
  obtain ⟨s,hs,h⟩ := eventually_iff_exists_mem.mp (r.match_rows z t ht)
  choose! u hu he using h
  refine ⟨u, ?_⟩
  filter_upwards [hs] with i hi
  choose c hc using he i hi
  refine ⟨hu i hi, Matrix.of c, ?_⟩
  unfold dock align stack samples errors
  rw [paths_back, cross_rows, ← rows_ribbon, ← rows_add, ← rows_add]
  exact congrArg rows (funext hc)

end Tour

variable [∀ i, NeZero (D i)]
variable {E : ThermalSystem w} {P : RowMaps E.cold}
variable {fee : ∀ {A}, E A → E A → ℝ → ℝ}

variable [ShearLaws] [TightFix E] [HasHol E]
variable {blue} {o x y : E V} {s T ζ L : ℝ}

theorem Tour.rim (r : Tour blue b v)
    (tune : Tuned w D η H)
    (tail : P.Tailed fee) (safe : P.BandInvariant band o)
    (hT : 0 ≤ T) (hζ : 0 ≤ ζ)
    (deep : max (fee x o T) (fee o x T) ≤ ζ)
    (hs : 0 ≤ s)
    (inner : Inner P x blue.g H s L)
    (t : ι → Circle) (z : Circle) (ht : Tendsto t w.U (𝓝 z)) :
    loss P M x x s (r.dock z t) ≤
      L + (1000*ζ + 8*T*Real.sqrt (Failure.limit («M» := M) (r.bad z))) := by
  obtain ⟨u,h⟩ := r.matching z t ht
  have hu : ∀ᶠ i in w.U, ∀ k, ‖u i k‖ ≤ exp (-H) :=
    h.mono fun _ hi => hi.1
  have hb := samples_bound tune (blue.spec.mono fun _ hi => hi.source_calm)
    (z := u) (hu.mono fun _ hi k => (hi k).trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr tune.2.1.le)))
  have he : Bound w (r.errors z t) 0 :=
    array_bound tune _ (by norm_num : (0:ℝ) ≤ 2)
      ((r.delta_est z t).mono fun _ hi k => (hi k).1)
  have hd : Bound w (r.dock z t) 0 :=
    align_bound _ _ _ (r.bound tune (fun i => (t i : ℂ)) (by simp))
  refine (loss_ribbon P x hs (hb.add he) hd (h.mono fun _ hi => hi.2)).ge.trans ?_
  refine (loss_add P x x s hb he).trans (add_le_add (inner u hu) ?_)
  refine loss_few P tail safe x hs hT hζ deep he ?_ _ ?_
  · exact (r.delta_est z t).mono fun _ hi => inBand_rows fun k => (hi k).2
  · exact .of_forall fun i k hk a b => by simp [errors,rows_apply,delta,hk]

theorem Tour.center (r : Tour blue b v) (x y : E V)
    (tune : Tuned w D η H) (hs : 0 ≤ s)
    (hv : ∀ᶠ i in w.U, ∀ k, ‖v i k‖ = 1) :
    loss P M x (if b then y else x) s (samples (if b then blue.F else blue.g) v) ≤
    loss P M x (if b then y else x) s (fun i => r.stack i 0) := by
  have hb := r.bound tune (fun _ => 0) (by simp)
  cases b with
  | false =>
    have ha := samples_bound tune (blue.spec.mono fun _ hi => hi.source_calm)
      (z := v) (hv.mono fun _ hi k => (hi k).le)
    refine (loss_ribbon P x hs ha hb ?_).le
    filter_upwards [r.returns] with i hi
    choose c _ hc using fun k => (hi k).source rfl
    refine ⟨Matrix.of c, ?_⟩
    rw [← rows_ribbon, samples, ← rows_add]
    exact congrArg rows (funext hc)
  | true =>
    refine (loss_diag («M» := M) P x y s hb (samples blue.F v) (le_refl 0) ?_).trans ?_
    · filter_upwards [r.returns] with i hi
      choose d hd he using fun k => (hi k).target rfl
      refine ⟨d, by simpa using hd, ?_⟩
      rw [stack, diag_rows]
      exact congrArg rows (funext he)
    · simp

variable {t B τ ω : ℝ}

theorem rebound (tune : Tuned w D η H) (tail : P.Tailed fee)
    (q : ErrorBudget η t T B ζ τ ω)
    (safe : P.BandInvariant band o)
    (deep : max (fee x o T) (fee o x T) ≤ ζ)
    (success : ∀ b, ∀ m ∈ menu b,
      m.Success x (if b then y else x) (fun z => run (MatrixIso.perm (m.perm z)) x) B τ ω)
    (hs : 0 ≤ s)
    (inner : Inner P x blue.g H s L) (b : Bool) :
    Outer P x (if b then y else x) (if b then blue.F else blue.g)
      s (L + returnCost B T ζ τ ω) := by
  intro v hv
  obtain ⟨r⟩ := tour blue b hv
  refine (r.center x y tune hs hv).trans ?_
  exact masked («M» := M) Subtype.val r.p P x (if b then y else x)
    q.B_pos.le q.T_pos.le q.tau_pos.le q.omega_pos
    (fun j => success b j.val j.property)
    r.stack r.analytic (r.bound tune) s L ζ
    (r.rim tune tail safe q.T_pos.le q.zeta_pos.le deep hs inner)

omit [TightFix E] [HasHol E] in
theorem terminal (tune : Tuned w D η H) (tail : P.Tailed fee)
    (safe : P.BandInvariant band o)
    (ht : 0 ≤ t)
    (short : max (fee x o t) (fee o x t) ≤ η) :
    Outer P x x blue.g (2*t) (1000*η) := by
  intro v hv
  have hb := samples_bound tune (blue.spec.mono fun _ hi => hi.source_calm)
    (z := v) (hv.mono fun _ hi k => (hi k).le)
  refine transfer P tail safe x ht tune.1.le short hb ?_
  filter_upwards [hv,blue.spec] with i hi he
  exact inBand_rows fun k => he.band _ (hi k).le

end CauchyEstimate
open CauchyEstimate

/-- Cauchy's bound from the elementary leakage laws. -/
theorem CauchyBound.of_estimates [ShearLaws] : CauchyBound where
  of_span P _ _ _ _ p hb o fix := safe_of_span P p hb o fix
  bound blue tune := target_bound blue tune
  estimate P _ tail _ _ _ _ η H _ _ blue tune _ _ _ _ _ _ q o x y safe short deep success := by
    obtain ⟨L,hl,hb⟩ := q.iterate (Inner P x blue.g H) (Outer P x x blue.g)
      (terminal tune tail safe q.t_pos.le short)
      (fun _ _ hs h => rebound tune tail q safe deep success hs h false)
      (fun s δ _ _ hδ hd h => shrink P tune
        (blue.spec.mono fun _ hi => hi.source_calm) s δ hδ hd h)
    refine (finish P blue tune (rebound tune tail q safe deep success (le_refl 0) hl true)).trans ?_
    linarith only [hb,q.eta_pos]
