module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Drift

/-!
# Small perturbations

Perturbations tiny in operator norm, or small-support perturbations
fixing the base point.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso

open Filter Matrix Circuit ShiftedLattice
open scoped BigOperators Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι} {A B : ThermalReg w}

private lemma two_le (ε : ℝ) (h : 0 < ε) :
    ∀ᶠ i in w.U, 2 ≤ Real.exp (ε / w.temp i) := by
  filter_upwards [w.eps_lim.eventually (ge_mem_nhds h)] with i hi
  have := (one_le_div (w.temp_pos i)).mpr ((w.temp_le i).trans hi)
  linarith [Real.add_one_le_exp (ε / w.temp i)]

private lemma correction (A : ThermalReg w) (m : Mats A.toFrame A)
    (h : ∀ᶠ i in w.U, ‖m i‖ ≤ 1 / 2) :
    ∃ d : A ⇝ A, Tight w.U w.temp d.mat ∧ ∀ᶠ i in w.U, d.mat i = 1 - m i := by
  let b i := if ‖m i‖ ≤ 1 / 2 then m i else 0
  have hb i : ‖b i‖ ≤ 1 / 2 := by unfold b; split <;> simp_all
  let f : Mats A.toFrame A := fun i => 1 - b i
  let g : Mats A.toFrame A := fun i => Ring.inverse (f i)
  have fg i : f i * g i = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_one_sub_of_norm_lt_one ((hb i).trans_lt (by norm_num)))
  have ft : Tight w.U w.temp f := fun ε he =>
    (two_le ε he).mono fun i hi =>
      (norm_sub_le ..).trans ((add_le_add l2_opNorm_one_le (hb i)).trans (by linarith))
  have gt : Tight w.U w.temp g := by
    intro ε he
    filter_upwards [two_le ε he] with i hi
    have e : g i = 1 + b i * g i :=
      sub_eq_iff_eq_add.mp (by simpa [f, sub_mul] using fg i)
    have q : ‖g i‖ ≤ 1 + 1/2 * ‖g i‖ := by
      conv_lhs => rw [e]
      exact (norm_add_le ..).trans (add_le_add l2_opNorm_one_le
        ((norm_mul_le ..).trans (by gcongr; exact hb i)))
    linarith
  exact ⟨⟨f, g, .tight fg (fun i => mul_eq_one_comm.mp (fg i)) ft gt⟩, ft,
    h.mono fun i hi => congrArg (1 - ·) (ite_eq_left hi)⟩

open LatticeAction

variable {X : ThermalReg w → Type*} [Wires X] [∀ a, Lattice (X a)] [∀ a, Book (X a)]
    [∀ a, MetricSpace (X a)] [LatticeAction X] [Anchor X] [Gallery X] {r : ℝ} {x : X A}

lemma fixes (d g h : A ⇝ A)
    (e : ∀ᶠ i in w.U,
      d.mat i - 1 = (Real.exp (-(2*r)/w.temp i):ℂ) • (g.mat i - h.mat i))
    (hg : run g (basePt A) = (basePt A : X A))
    (hh : run h (basePt A) = (basePt A : X A))
    (hx : Strip x (basePt A) r) :
    run d x = x := by
  have m (k : A ⇝ A) (hk : run k (basePt A) = (basePt A : X A)) :
      shift (run k x) (-(2*r)) ≤ x := by
    have q := (le_run k _ _).mpr hx.1
    rw [run_shift, hk] at q
    have q' := q.trans (shift_mono_left _ hx.2)
    simpa [shift_shift, ← two_mul] using shift_mono_left (-(2*r)) q'
  apply eq_of_le_of_vol _ (vol_run _ _).ge
  refine (Gallery.span d idG g h 0 (-(2*r)) (-(2*r)) ?_ x).trans
    (sup_le (sup_le (by rw [shift_zero]; exact (run_id x).le) (m _ hg)) (m _ hh))
  filter_upwards [e] with i hi
  have n : ‖(Real.exp (-(2*r)/w.temp i):ℂ)‖ ≤ _ :=
    le_of_eq (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)])
  refine ⟨1, _, -(Real.exp (-(2*r)/w.temp i):ℂ), by simp, n, by rwa [norm_neg], ?_⟩
  rw [sub_eq_iff_eq_add.mp hi, one_smul, neg_smul, smul_sub]
  abel

lemma run_of_close (d : A ⇝ A)
    (h : ∀ᶠ i in w.U, ‖d.mat i - 1‖ ≤ Real.exp (-(2*r)/w.temp i))
    (hx : Strip x (basePt A) r) :
    run d x = x := by
  let a i := (Real.exp (-(2*r)/w.temp i):ℂ)
  let m : Mats A.toFrame A := fun i => (1/2 / a i) • (d.mat i - 1)
  have ne i : a i ≠ 0 := by unfold a; exact_mod_cast (Real.exp_pos _).ne'
  have b : ∀ᶠ i in w.U, ‖m i‖ ≤ 1/2 := by
    filter_upwards [h] with i hi
    unfold m a
    rw [norm_smul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), norm_div, norm_one, Complex.norm_ofNat]
    rw [div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos _)]
    gcongr
  obtain ⟨g,t,e⟩ := correction A (-m) (by simpa using b)
  obtain ⟨k,u,f⟩ := correction A m b
  refine fixes d g k ?_ (run_base_of_tight _ _ t) (run_base_of_tight _ _ u) hx
  filter_upwards [e,f] with i hi hj
  rw [hi, hj, Pi.neg_apply, sub_neg_eq_add,
    show 1 + m i - (1 - m i) = m i + m i by abel]
  unfold m
  rw [← add_smul, smul_smul, ← add_div, add_halves,
    show _ * (1 / a i) = 1 from mul_one_div_cancel (ne i), one_smul]

variable [∀ a, Priced (X a)]

lemma run_of_sparse (d : A ⇝ A) (hd : run d (basePt A) = (basePt A : X A))
    (p : ∀ i, A i → Prop) [∀ i, DecidablePred (p i)]
    (hp : Tendsto (fun i => (Fintype.card {x // p i x} : ℝ) / Fintype.card (A i)) w.U (𝓝 0))
    (e : ∀ᶠ i in w.U, ∀ j k, ¬ p i j → (d.mat i - 1) k j = 0) (x : X A) :
    run d x = x := by
  let : IsometricGates X := LatticeAction.rig
  have l := tendsto_clip x (basePt A)
  refine tendsto_nhds_unique ((continuous_run d).continuousAt.tendsto.comp l)
    (l.congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  apply Eq.symm
  let s i j := if p i j then 2*r else 0
  have L (c : ℝ) : Tendsto (fun i => 𝔼 j, if p i j then c else 0) w.U (𝓝 0) := by
    simpa [Finset.expect_eq_sum_div_card, ← Finset.sum_filter, Fintype.card_subtype,
      div_mul_eq_mul_div] using hp.mul_const c
  have L2 : Tendsto (fun i => 𝔼 j, (s i j)^2) w.U (𝓝 0) := by
    simpa [s, apply_ite (· ^ 2)] using L ((2*r)^2)
  have h : Admissible w.U A.toFrame s :=
    ⟨L _, 1, L2.eventually (ge_mem_nhds zero_lt_one)⟩
  have f : run (dial A h) (basePt A) = (basePt A : X A) := by
    have m := (phaseInvariant_base X A).dist_sq_le h (C := 0) fun ε hε =>
      L2.eventually (ge_mem_nhds (by simpa))
    exact (dist_eq_zero.mp (sq_eq_zero_iff.mp (m.antisymm (sq_nonneg _)))).symm
  refine fixes d ((dial A h : MatrixIso A A) ⨟ d) _ ?_ ?_ f (clip_strip _ _ hr)
  · filter_upwards [e] with i hi
    rw [show _ - (dial A h).mat i = (d.mat i - 1) * (dial A h).mat i by rw [sub_mul, one_mul],
      mat_dial, expDiag]
    ext k j
    rw [Matrix.smul_apply, mul_diagonal, smul_eq_mul, mul_left_comm]
    by_cases u : p i j
    · rw [show s i j = 2*r from ite_eq_left u, ← Complex.ofReal_mul,
        ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero, Complex.ofReal_one, mul_one]
    · rw [hi j k u, zero_mul]
  · rw [run_seq, f, hd]

lemma perm_small (e : ∀ i, A i ≃ A i)
    (h : Tendsto (fun i => (Fintype.card {x // e i x ≠ x} : ℝ) / Fintype.card (A i)) w.U (𝓝 0))
    (x : X A) : run (perm (Y := A) e) x = x := by
  refine run_of_sparse _ (run_perm_base X _) _ h (.of_forall fun i j k ne => ?_) _
  have : e i j = j := not_not.mp ne
  simp [Equiv.pmat_apply', this, Matrix.one_apply]
