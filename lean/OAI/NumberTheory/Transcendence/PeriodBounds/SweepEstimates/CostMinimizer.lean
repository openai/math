module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.SmoothOscillation
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.RecurrenceComparison
import all OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.PenalizedMinimum

/-!
# Exact cost minimizer

*Arithmetic estimates* §G4. Reuses our main-sweep machinery in SweepEstimates.Screen. We need precisely
the private fee, dyadic monotonicity, single-step existence, convergence,
first variation and recurrence results there; hence importing all
(private, own file).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.MeshScale

open Vec OAI.NumberTheory.Transcendence.Schanuel.CAT Filter ENNReal
open scoped Kinetic Topology

variable [Digit] [Kinetic] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}

private def hall : Stage (X A t) := { nodeStage with
  D := Set.univ
  complete := isClosed_univ.isComplete
  convex := fun _ _ _ _ _ => trivial
  invariant := fun _ _ _ => trivial
}

omit [Kinetic] [A.FlagInterpolation] [A.Fold] in
private theorem rate_nonneg (x : X A t) (n : ℕ) : 0 ≤ chordRate x n :=
  div_nonneg dist_nonneg (Stage.pitch_pos n).le

private theorem rate_limit (x : X A t) :
    Tendsto (fun n => ENNReal.ofReal (chordRate x n)) atTop (𝓝 (speed x)) :=
  ((Speed.atA.speed_limit x).comp (Stage.pitch_right.mono_right
    (nhdsGT_le_nhdsNE _))).congr fun n => by
      rw [Function.comp_apply, abs_of_pos (Stage.pitch_pos n)]; rfl

private theorem limit_sq (x : X A t) :
    Tendsto (fun n => ENNReal.ofReal (chordRate x n ^ 2)) atTop (𝓝 (speed x ^ 2)) := by
  simp only [ofReal_pow (rate_nonneg x _)]
  exact ENNReal.Tendsto.pow (rate_limit x)

private theorem hall_fee (r : ℝ) (f x : X A t) (n : ℕ) :
    hall.fee r f (half n) x = dist f x ^ 2 + chordRate x n ^ 2 / r ^ 2 := by
  rw [Stage.fee, dist_comm x]; rfl

private theorem rate_mono (x : X A t) : Monotone (fun n => chordRate x n ^ 2) := by
  suffices eq : (fun n => chordRate x n ^ 2) = fun n => hall.fee 1 x (half n) x from
    eq.symm ▸ hall.mono_fee x
  funext n; simp [hall_fee]

public theorem dyadic : Dyadic A t where
  increasing := rate_mono
  sup x := tendsto_nhds_unique (limit_sq x)
    (tendsto_atTop_iSup fun _ _ h => ofReal_le_ofReal (rate_mono x h))
  lipschitz x _C h := MoreSpeed.atA.dial_dist
    ((Speed.atA.dial_iff ((rate_nonneg x 0).trans (h 0))).mpr
      (le_of_tendsto' (rate_limit x) fun n => ofReal_le_ofReal (h n)))

variable {k : ℝ}

local notation "E" => ENNReal.ofReal

private theorem cost_limit (hk : 0 < k) (f x : X A t) :
    Tendsto (fun n => E ((k^2)⁻¹ * hall.fee k⁻¹ f (half n) x)) atTop (𝓝 (cost k f x)) := by
  unfold cost
  refine ((limit_sq x).add_const _).congr fun n => ?_
  rw [← ofReal_add (sq_nonneg _) (by positivity), hall_fee]
  congr 1
  field_simp
  exact add_comm ..

private theorem variance {f w : X A t} (hk : 0 < k)
    (z : ℕ → X A t) (hz : ∀ n, hall.Minim k⁻¹ f (half n) (z n))
    (h : Tendsto z atTop (𝓝 w)) (y : X A t) :
    cost k f w + E ((k^2)⁻¹ * dist w y ^ 2) ≤ cost k f y := by
  apply le_of_tendsto' ((cost_limit hk f w).add_const _)
  intro m
  have p := hall.continuous_fee (r := k⁻¹) (a := f) (h := half m)
  have p1 := ENNReal.tendsto_ofReal ((p.tendsto w |>.comp h).const_mul (k^2)⁻¹)
  have p2 := ENNReal.tendsto_ofReal (((h.dist (tendsto_const_nhds (x := y))).pow 2).const_mul (k^2)⁻¹)
  apply le_of_tendsto_of_tendsto (p1.add p2) (cost_limit hk f y)
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [Function.comp_apply, ← ofReal_add, ← mul_add]
  · exact ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      ((add_le_add (hall.mono_fee (z n) hn) le_rfl).trans ((hz n).vari (Set.mem_univ _)))
      (by positivity))
  · rw [hall_fee]; positivity
  · positivity

private theorem fixed {f x : X A t} {r h : ℝ} (hx : hall.Minim r f h x) (hf : f.Maxwell)
    (hr : 0 < r) (hh : 0 < h) :
    x.Maxwell := by
  let K : Set (X A t) := nodeStage.D
  have hp := nodeStage.convex.projects nodeStage.complete ⟨f, hf⟩
  have m (s : ℝ) : dist (hall.g s x) (project K (hall.g s x)) ≤ dist x (project K x) :=
    ((hp _).dist_le (nodeStage.invariant s (hp x).mem)).trans_eq ((nodeStage.iso s).dist_eq _ _)
  have recn := (hx.recurrence hr hh (Set.subset_univ K) hf hp).trans (add_le_add (m _) (m _))
  have eq : x = project K x := dist_le_zero.mp
    (nonpos_of_mul_nonpos_right (by linarith only [recn]) (show 0 < (r*h)^2 by positivity))
  rw [eq]
  change project K x ∈ K
  exact (hp x).mem

private theorem minim_triad {f x : X A t} (hk : 0 < k) {h : ℝ} (hh : 0 < h)
    (hx : hall.Minim k⁻¹ f h x) :
    Triad (h/k) (x.dial h) (x.dial (-h)) f x := by
  -- As in Minim.recurrence.
  apply Triad.of_bound
  intro y
  change 0 ≤ (dist (hall.g h x) y ^ 2 - dist (hall.g h x) x ^ 2) +
    (dist (hall.g (-h) x) y ^ 2 - dist (hall.g (-h) x) x ^ 2) + _
  have hm z : dist (hall.g (-h) x) z = dist x (hall.g h z) := by
    rw [← (hall.iso h).dist_eq, ← hall.add, add_neg_cancel, hall.zero]
  rw [dist_comm (hall.g h x) x, hm y, hm x, div_eq_inv_mul]
  have he := hx.edge (inv_pos.mpr hk) hh (Set.mem_univ y)
  rw [cross, (hall.iso h).dist_eq] at he
  linear_combination he + (2 + (k⁻¹ * h)^2) * sq_nonneg (dist x y)

omit [Kinetic] [A.FlagInterpolation] [A.Fold] in
public structure Resolves (k C : ℝ) (f w : X A t) : Prop where
  node : w.Maxwell
  bound : cost k f w ≤ E (C/k)
  vari (y : X A t) : cost k f w + E ((k^2)⁻¹ * dist w y ^ 2) ≤ cost k f y
  profile (R M : ℝ) (hR : 2 < R)
      (source : ∀ s, ∀ᶠ n in atTop, dist (f.dial s).val (daub A t (wave t (wash R) k s) n) ≤ M)
      (s : ℝ) :
    dist (w.dial s).val (paint A t (traceAt t R k s)) ≤ M + (layerBond t + 1)

private theorem resolves {C : ℝ} (hC : 0 ≤ C) (hk : 0 < k)
    {f x : X A t} (hf : f.Maxwell) (hx : cost k f x ≤ E (C/k)) :
    ∃ w, Resolves k C f w := by
  choose z hz using fun n => hall.exists_minim (Set.mem_univ f) k⁻¹ (half n)
  have uc (n) : hall.fee k⁻¹ f (half n) (z n) ≤ C/k * (k^2) := by
    rw [← div_le_iff₀ (by positivity), div_eq_inv_mul,
        ← ENNReal.ofReal_le_ofReal_iff (by positivity)]
    apply le_trans _ hx
    apply ge_of_tendsto (cost_limit hk f x)
    filter_upwards [eventually_ge_atTop n] with m hm
    exact ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (((hz n).fee_le (Set.mem_univ x)).trans (hall.mono_fee x hm))
      (by positivity))
  obtain ⟨w, -, h⟩ := hall.converges z hz uc
  have vari := variance hk z hz h
  refine ⟨w, ?_, (le_self_add.trans (vari x)).trans hx, vari, ?_⟩
  · change w ∈ nodeStage.D
    exact nodeStage.complete.isClosed.mem_of_tendsto h
      (Eventually.of_forall fun n => fixed (hz n) hf (inv_pos.mpr hk) (Stage.pitch_pos _))
  intro R M hR source s
  have wav := Stage.pitch_right.eventually (waving hR hk _ source)
  have iso u : Isometry fun y : X A t => (y.dial u).val :=
    StateSpace.isometry_val.comp (StateSpace.isometry_dial u)
  apply le_of_tendsto ((((iso s).continuous.tendsto w).comp h).dist tendsto_const_nhds)
  filter_upwards [wav] with n hn
  apply hn (fun u => ((z n).dial u).val) (dist (z n) f) _ (fun u => ((iso u).dist_eq _ _).le) s
  intro u
  rw [sub_eq_add_neg, StateSpace.dial_add, StateSpace.dial_add]
  have htr := (minim_triad hk (Stage.pitch_pos n) (hz n)).map (iso u)
  exact htr

public section

variable {C : ℝ} {f w : X A t}

section
omit [Kinetic] [A.FlagInterpolation] [A.Fold]

theorem Resolves.least (hw : Resolves k C f w) (y : X A t) :
    cost k f w ≤ cost k f y :=
  le_self_add.trans (hw.vari y)

theorem Resolves.unique (hw : Resolves k C f w) (hk : 0 < k)
    (y : X A t) (hy : cost k f y ≤ cost k f w) :
    y = w := by
  by_contra e
  have dy : 0 < dist w y := dist_pos.mpr (Ne.symm e)
  have p : 0 < E ((k^2)⁻¹ * dist w y ^ 2) := ofReal_pos.mpr (by positivity)
  exact p.not_ge ((ENNReal.add_le_add_iff_left
    ((hw.bound.trans_lt ofReal_lt_top).ne)).mp (by rw [add_zero]; exact (hw.vari y).trans hy))

theorem Resolves.low (hw : Resolves k C f w) : speed w ^ 2 ≤ E (C/k) :=
  le_self_add.trans hw.bound

theorem Resolves.near (hw : Resolves k C f w) (hC : 0 ≤ C) (hk : 0 < k) :
    dist f w ≤ Real.sqrt C * Real.sqrt k := by
  have h : (k^2)⁻¹ * dist f w ^ 2 ≤ C/k :=
    (ofReal_le_ofReal_iff (by positivity)).mp (le_add_self.trans hw.bound)
  rw [← sq_le_sq₀ dist_nonneg (by positivity), mul_pow, Real.sq_sqrt hC, Real.sq_sqrt hk.le]
  field_simp at h
  exact h.trans_eq (mul_comm ..)

theorem Resolves.support_zero (hw : Resolves k C f w) (hC : 0 ≤ C) (hk : 0 < k)
    (y : X A t) (B r : ℝ) (h : dist y w ≤ B * r * Real.sqrt k) :
    speed w ^ 2 ≤ speed y ^ 2 + E ((2 * Real.sqrt C * B) * r / k) := by
  have v := hw.vari y
  rw [cost, cost, add_assoc] at v
  refine (ENNReal.add_le_add_iff_right
    ((ENNReal.add_lt_top.mpr ⟨ofReal_lt_top, ofReal_lt_top⟩).ne)).mp (v.trans ?_)
  rw [add_assoc]
  apply add_le_add le_rfl
  refine (ofReal_le_ofReal ?_).trans (ofReal_add_le.trans (add_le_add le_rfl ofReal_add_le))
  rw [dist_comm y] at h
  have cross : dist f w * dist w y ≤ Real.sqrt C * B * r * k := by
    apply (mul_le_mul (hw.near hC hk) h dist_nonneg (by positivity)).trans_eq
    linear_combination Real.sqrt C * B * r * Real.sq_sqrt hk.le
  field_simp
  linear_combination pow_le_pow_left₀ dist_nonneg (dist_triangle f w y) 2 + 2 * cross

end

theorem Resolves.support (hw : Resolves k C f w) (hC : 0 ≤ C) (hk : 0 < k)
    (s : ℝ) (y : X A t) (B r : ℝ) (h : dist y (w.dial s) ≤ B * r * Real.sqrt k) :
    speed (w.dial s) ^ 2 ≤ speed y ^ 2 + E ((2 * Real.sqrt C * B) * r / k) := by
  rw [MoreSpeed.atA.speed_dial, ← MoreSpeed.atA.speed_dial y (-s)]
  apply hw.support_zero hC hk
  rwa [← (StateSpace.isometry_dial s).dist_eq, ← StateSpace.dial_add, add_neg_cancel, StateSpace.dial_zero]

theorem resolves_stylus {R : ℝ} (hC : 0 ≤ C) (hk : 0 < k) {x : X A t}
    (hf : (center R k : X A t).Maxwell) (hx : cost k (center R k) x ≤ E (C/k)) :
    Resolves k C (center R k) (stylus R k : X A t) := by
  obtain ⟨w, hw⟩ := resolves hC hk hf hx
  have hu : ∀ y, cost k (center R k) (stylus R k : X A t) ≤ cost k (center R k) (y : X A t) :=
    Classical.epsilon_spec
      (p := fun z => ∀ y, cost k (center R k) (z : X A t) ≤ cost k (center R k) (y : X A t))
      ⟨w, hw.least⟩
  rwa [hw.unique hk _ (hu w)]

end
end OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.MeshScale
