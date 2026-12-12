module

public import OAI.NumberTheory.Transcendence.Curves.Integrals.PathMatrix
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Comparison
import Mathlib.Topology.Separation.Lemmas

/-!
# Punctured line matrices

We compute the integrals of dlog and deduce existence of path matrices in
the Tate triangular shape.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Analytic Topology Filter unitInterval

variable {C : Type*} [TopologicalSpace C] [Plots C] {x y : C}

namespace HasPathDerivAt

variable {F : PathFn x ℂ} {ω : (ℂ → C) → ℂ → ℂ}

theorem chain {γ : πpath x y} (h : HasPathDerivAt F γ ω)
    {f : ℂ → ℂ} {d} (hf : HasDerivAt f d (F γ)) :
    HasPathDerivAt (fun _ δ => f (F δ)) γ (fun p z => d * ω p z) := by
  obtain ⟨g, hg, h⟩ := h
  refine ⟨_, hg.comp f, ?_⟩
  rintro p t rfl hp
  exact (hg.self.symm ▸ hf : HasDerivAt f d (g (p t))).comp t (h rfl hp)

theorem branch_continuousAt [IsAnalyticCurve C] {T : Type*} [TopologicalSpace T]
    {p : T → C} {q : ∀ t, πpath x (p t)} {t : T}
    (h : HasPathDerivAt F (q t) ω) (hp : ContinuousAt p t) (hq : BranchAt p q t) :
    ContinuousAt (fun u => F (q u)) t := by
  obtain ⟨g, hg, h⟩ := h
  obtain ⟨e, he⟩ := IsAnalyticCurve.charts (p t)
  have : ContinuousAt g (p t) := by
    refine ((h (e.left_inv he) (e.symm_regAt (e.map_source he))).continuousAt.comp
      (e.continuousAt he)).congr ?_
    filter_upwards [e.eventually_left_inv he] with _ h
    exact congrArg g h
  exact (this.comp hp).congr (EventuallyEq.symm (hg.branch hq))

end HasPathDerivAt

@[simp] theorem iteratedIntegral_cast (γ : πpath x y)
    {x' y' : C} (hx : x' = x) (hy : y' = y) (l) :
    iteratedIntegral (γ.cast hx hy) l = iteratedIntegral γ l := by
  subst_vars
  simp

namespace OneForm

/-- Logarithmic differential. -/
def dlog (f : C → ℂ) (hf : ∀ z, HolAt f z) (hne : ∀ z, f z ≠ 0) : OneForm C :=
  mul _ (fun z => (hf z).inv (hne z)) (d f hf)

variable (f : C → ℂ) (hf : ∀ z, HolAt f z) (hne : ∀ z, f z ≠ 0)

theorem dlog_eval {p : ℂ → C} {t} (hp : HolAt p t) :
    (dlog f hf hne).eval p t = deriv (f ∘ p) t / f (p t) := by
  rw [dlog, mul_eval, d_eval _ _ hp, div_eq_inv_mul]

variable [IsAnalyticCurve C]

theorem exp_dlog (γ : πpath x y) :
    Complex.exp (iteratedIntegral γ [dlog f hf hne]) = f y / f x := by
  have : Complex.exp (-iteratedIntegral γ [dlog f hf hne]) * f y = f x := by
    revert y
    apply PathFn.unique_all
    · simp
    intro y γ
    refine ⟨_, ?_, .const ..⟩
    refine (((single_deriv ..).chain ((hasDerivAt_id' _).neg.cexp)).mul
      (pathDeriv_of_hol f hf _)).congr ?_
    rintro p t rfl hp
    rw [dlog, mul_eval]
    field_simp [hne]
    simp
  rw [eq_div_iff (hne x), ← this, Complex.exp_neg]
  simp

theorem integral_dlog (p : Path x y) (l : I → ℂ) (hl : Continuous l)
    (he : ∀ t, Complex.exp (l t - l 0) = f (p t) / f (p 0)) :
    iteratedIntegral (.mk p) [dlog f hf hne] = l 1 - l 0 := by
  let g (t) := iteratedIntegral (.mk (p.subpath 0 t)) [dlog f hf hne] - (l t - l 0)
  have hg : Continuous g :=
    Continuous.sub (continuous_iff_continuousAt.mpr (fun t => (single_deriv ..).branch_continuousAt
      (p.continuous.continuousAt) (branchAt_subpath p 0 t))) (hl.sub continuous_const)
  have h : Set.range g ⊆ Set.range (fun n : ℤ => n * tatePeriod) := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (show Complex.exp (g t) = 1 from
      Complex.exp_eq_exp_iff_exp_sub_eq_one.mp (by rw [exp_dlog, he]))
    exact ⟨n, hn.symm⟩
  have eq : g 1 = g 0 :=
    Set.Countable.isTotallyDisconnected (Set.countable_range _) _ h (isPreconnected_range hg)
      (Set.mem_range_self _) (Set.mem_range_self _)
  simpa [g, sub_eq_zero] using eq

end OneForm

theorem single_conjugate [IsAnalyticCurve C] (γ : πpath x y) (δ : πpath y y) (ω) :
    iteratedIntegral ((γ.trans δ).trans γ.symm) [ω] = iteratedIntegral δ [ω] := by
  rw [single_trans, single_trans, add_comm (iteratedIntegral γ _),
    add_assoc, ← single_trans]
  simp

section

variable {α : Type} (p : α ↪ ℂ)

theorem poleForm_eq_dlog (i : α) :
    poleForm p i =
      OneForm.dlog (fun z : poleDomain p => (z : ℂ) - p i)
        (fun _ => regAt_subtype_val.sub regAt_const)
        (fun z => sub_ne_zero.mpr (ne_pole p z i)) := by
  ext f t hf
  rw [OneForm.dlog_eval _ _ _ hf, poleForm_eval _ _ hf]
  simp only [Function.comp_def, deriv_sub_const]

variable [Finite α] {x y : poleDomain p}

theorem exp_single_pole (i) (γ : πpath x y) :
    Complex.exp (iteratedIntegral γ [poleForm p i]) =
      ((y : ℂ) - p i) / ((x : ℂ) - p i) := by
  rw [poleForm_eq_dlog, OneForm.exp_dlog]

theorem single_pole_log (i) (γ : Path x y) (l : I → ℂ) (hl : Continuous l)
    (he : ∀ t, Complex.exp (l t - l 0) =
      ((γ t : ℂ) - p i) / ((γ 0 : ℂ) - p i)) :
    iteratedIntegral (.mk γ) [poleForm p i] = l 1 - l 0 := by
  rw [poleForm_eq_dlog]
  exact OneForm.integral_dlog _ _ _ _ _ hl he

/-- Dlog vanishes around a loop whose image lies in an open disk disjoint from the pole. -/
theorem single_pole_small (i) (γ : Path x x) (a : ℂ)
    (h : ∀ t, ‖(γ t : ℂ) - a‖ < ‖a - p i‖) :
    iteratedIntegral (.mk γ) [poleForm p i] = 0 := by
  have ha : 0 < ‖a - p i‖ := lt_of_le_of_lt (norm_nonneg _) (h 0)
  have h' := norm_pos_iff.mp ha
  let f (z : poleDomain p) := ((z : ℂ) - p i)/(a - p i)
  have hf (z) : f z ≠ 0 := div_ne_zero (sub_ne_zero.mpr (ne_pole p z i)) h'
  rw [single_pole_log p i γ (fun t => Complex.log (f (γ t)))]
  · simp
  · refine (show Continuous (f ∘ γ) by unfold f; fun_prop).clog (fun t => ?_)
    have : ‖f (γ t) - 1‖ < 1 := by
      rw [show f (γ t) - 1 = ((γ t : ℂ) - a)/(a - p i) by unfold f; field_simp; ring]
      rw [norm_div]
      exact (div_lt_one ha).mpr (h t)
    exact Complex.ball_one_subset_slitPlane (by rw [Metric.mem_ball, dist_eq_norm]; exact this)
  · intro t
    rw [Complex.exp_sub, Complex.exp_log (hf _), Complex.exp_log (hf _)]
    exact div_div_div_cancel_right₀ h' _ _

variable [DecidableEq α]

theorem PositiveAround.single_pole (i j : α) (γ : πpath x x)
    (h : PositiveAround (p j) γ) :
    iteratedIntegral γ [poleForm p i] = if i = j then tatePeriod else 0 := by
  split
  · subst j
    obtain ⟨u, y, a, q, hu, -, hq, rfl⟩ := h 1 one_pos
    rw [single_conjugate, single_pole_log p _ _ (fun t => tatePeriod * (t : ℝ)) (by fun_prop)]
    · simp
    intro t
    rw [hq, hq]
    simp [tatePeriod, mul_div_cancel_left₀ _ hu]
  · rename_i ne
    obtain ⟨u, y, a, q, -, hu, hq, rfl⟩ :=
      h ‖p j - p i‖ (norm_pos_iff.mpr (sub_ne_zero.mpr (p.injective.ne (Ne.symm ne))))
    rw [single_conjugate]
    apply single_pole_small _ _ _ (p j)
    intro t
    simpa [hq, Complex.norm_exp] using hu

theorem exists_normal_pole_basis [FreeLine] :
    ∃ b : PathBasis (poleDomain p) α, ∀ (x) (i j : α),
      iteratedIntegral (b.gen x j) [poleForm p i] = if i = j then tatePeriod else 0 := by
  obtain ⟨b, h⟩ := FreeLine.positive (poleDomain p) p rfl
  exact ⟨b, fun x i j => PositiveAround.single_pole p _ _ _ (h x j)⟩

open MixedTate Matrix Series

/-- Construction of comparison matrices after a left and right adjustment
of holonomy, for use with tangential endpoints. -/
theorem exists_adjusted_matrix [FreeLine] (x y : poleDomain p)
    {n : ℕ} (L R : TWords ℂ α n) (hL : aug L = 1) (hR : aug R = 1) :
    ∃ P : TMatrix (Word α n), IsWordMatrix (Submodule.span ℚ
      (Set.range (fun γ : πpath x y => L * poleHolonomy p (.fin n) γ * R))) P := by
  obtain ⟨b, hb⟩ := exists_normal_pole_basis p
  let B := b.comparison n (poleForm p) x y
  let F : TWords ℂ α n →ₗ[ℂ] TWords ℂ α n := (LinearMap.mulRight _ R).comp
    ((LinearMap.mulLeft _ L).comp B)
  have ht : TriDeg (fun w : Word α n => (w.val.length : ℤ)) tatePeriod (Series.toMatrix F) := by
    intro v w h
    dsimp only at h ⊢
    have hw : (B (W w.val)).OrderGE v.val.length :=
      b.orderGE_lift _ _ _ ((orderGE_W _).mono (by omega))
    rw [Series.toMatrix_apply]
    change (L * B (W w.val) * R) v.val = _
    rw [(hw.mul_left L).leading_mul_right, hw.leading_mul_left, hL, hR, one_mul, mul_one,
      ← Series.toMatrix_apply B v w]
    unfold B PathBasis.comparison
    rw [b.tri_lift (r := tatePeriod) _ _ _ _ _ _ (by omega), zpow_natCast]
    · split
      · subst v; rfl
      · rfl
    · intro hn i j
      change holonomy _ _ _ _ = _
      rw [holonomy_apply _ _ (show (Bound.fin n).Allows [i].length from hn)]
      exact hb x i j
  let P := TMatrix.ofMatrix _ _ ht
  refine ⟨P, fun _ => rfl, ?_⟩
  have hcol : wordColumn P = (fun w => F (W w.val)) := by
    funext w
    apply Series.coeff_injective
    funext v
    rw [coeff_eq, coeff_eq, wordColumn_coeff]
    exact Series.toMatrix_apply _ _ _
  have hpath (γ : πpath x y) :
      L * poleHolonomy p (.fin n) γ * R = F (b.betti ℂ n γ) := by
    unfold poleHolonomy
    rw [← b.comparison_betti]
    rfl
  simp_rw [hcol, hpath]
  exact (b.span_apply x y (F.restrictScalars ℚ)).symm

theorem exists_path_matrix [FreeLine] (x y : poleDomain p) (n : ℕ) :
    ∃ P, IsPathMatrix p x y n P := by
  simpa only [one_mul, mul_one] using! exists_adjusted_matrix p x y (n := n) 1 1 (map_one _) (map_one _)

end

end OAI.NumberTheory.Transcendence.Curves
