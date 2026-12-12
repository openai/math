module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.CircleTransport
import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Analytic

/-!
# Composite growth on a sampling surface

`Surface.more`: can increase the depth, still obtain
the Bloom estimate. Here stated when 0 ≤ S false to
avoid any sign dependence.

`Surface.overtones`: more generally, estimates without radial factor.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

open MarkedSystems CompositeHeights PuiseuxBounds VolumeComparison Puiseux Real Filter _root_.Topology

/-- Grow knot estimate at a point. -/
private lemma amplify {P : Leaves (Puiseux Bool qbar)} {X : Type} [Fintype X] [DecidableEq X]
    {n : ℕ} {g : Matrix X X (Puiseux Bool qbar)} (h : Knot P n g)
    {σ : qbar →+* ℂ} {z : Bool → ℂ} {c : ℝ} (hc : 1 ≤ c)
    (base : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] {f : Matrix Y Y (Puiseux Bool qbar)},
      Knot P 0 f → AbsoluteM σ z f ∧ opNorm none (evalM σ z f) ≤ exp c) :
    AbsoluteM σ z g ∧ opNorm none (evalM σ z g) ≤ exp (2^n * c) := by
  have one (n : ℕ) : c ≤ 2^n * c :=
    le_mul_of_one_le_left (zero_le_one.trans hc) (one_le_pow₀ (by norm_num))
  have succ (n : ℕ) : exp (2^(n+1) * c) = exp (2^n * c) * exp (2^n * c) := by
    rw [pow_succ, mul_two, add_mul, exp_add]
  have two (n : ℕ) : 2 ≤ exp (2^n * c) :=
    le_trans (by norm_num) ((add_le_add (hc.trans (one n)) le_rfl).trans (add_one_le_exp _))
  have more (n : ℕ) : exp (2^n * c) ≤ exp (2^(n+1) * c) := by
    rw [succ]
    exact le_mul_of_one_le_left (exp_pos _).le (le_trans (by norm_num) (two n))
  have leaf (n : ℕ) {Y : Type} [Fintype Y] [DecidableEq Y] {f : Matrix Y Y (Puiseux Bool qbar)}
      (k : Knot P 0 f) : AbsoluteM σ z f ∧ opNorm none (evalM σ z f) ≤ exp (2^n * c) :=
    ⟨(base k).1, (base k).2.trans (exp_le_exp.mpr (one n))⟩
  induction h with
  | seed k => exact leaf _ (.seed k)
  | perm => exact leaf _ (.perm _)
  | single => exact leaf _ (.single ..)
  | zero => exact leaf _ .zero
  | @neg _ _ _ _ A _ ih =>
    have eq : evalM σ z (-A) = -evalM σ z A := by ext; simp
    rw [eq, opNorm_neg]
    exact ⟨fun i j => (ih.1 i j).neg, ih.2.trans (more _)⟩
  | add _ _ ih ig =>
    refine ⟨ih.1.add ig.1, ?_⟩
    rw [evalM_add ih.1 ig.1, succ]
    refine (opNorm_add_le ..).trans ((add_le_add ih.2 ig.2).trans ?_)
    rw [← two_mul]
    exact mul_le_mul_of_nonneg_right (two _) (exp_pos _).le
  | mul _ _ ih ig =>
    refine ⟨ih.1.mul ig.1, ?_⟩
    rw [evalM_mul ih.1 ig.1, succ]
    exact (opNorm_mul_le ..).trans (mul_le_mul ih.2 ig.2 (opNorm_nonneg ..) (exp_pos _).le)
  | kron _ _ ih ig =>
    refine ⟨ih.1.kron ig.1, ?_⟩
    rw [evalM_kron ih.1 ig.1, succ, opNorm_kron]
    exact mul_le_mul ih.2 ig.2 (opNorm_nonneg ..) (exp_pos _).le
  | @reindex _ _ _ _ _ _ _ A e _ ih =>
    refine ⟨fun i j => ih.1 _ _, ?_⟩
    change opNorm none ((evalM σ z A).reindex e e) ≤ _
    rw [opNorm_reindex]
    exact ih.2.trans (more _)

variable {A I : Type} [CommRing A] [Algebra ℚ A]
  {B : I → Build A} {m : Option (Sheet A)} {V : I → Finset A} {a : Rig B}
  {L : ℕ} {σ : qbar →+* ℂ} {S : Bool → ℝ}

private lemma price_limit (e : ℕ+) (S : Bool → ℝ) (θ) :
    Tendsto (fun z => 1 - log (‖z false‖ ^ e.val)) (𝓝 (tint (mesh e) S θ))
      (𝓝 (1 + S false)) := by
  let t := tint (mesh e) S θ
  have pos : 0 < ‖t false‖ := by simp [t, norm_tint]
  let p := fun z : Bool → ℂ => 1 - log (‖z false‖ ^ e.val)
  have pt : p t = 1 + S false := by
    change 1 - log (‖t false‖ ^ (mesh e false).val) = _
    simp [t, norm_tint_pow]
  rw [← pt]
  exact continuousAt_const.sub
    (((continuous_apply false).norm.continuousAt.pow _).log (pow_pos pos _).ne')

public theorem Surface.overtones (surf : Surface m V a L σ S) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ θ, ∀ᶠ z in 𝓝 (tint (mesh a.e) S θ),
        ∀ {D} {X : Type} [Fintype X] [DecidableEq X] {g : Matrix X X (Puiseux Bool qbar)},
          Knot (a.Steps m V D) n g →
          AbsoluteM σ z g ∧
          (∀ i j, DifferentiableAt ℂ (fun y => evalM σ y g i j) z) ∧
          log⁺ (opNorm none (evalM σ z g)) ≤ M * (D + 1 : ℝ) := by
  obtain ⟨H, H₀, s⟩ := surf.bloom
  let R := |1 + S false| + 1
  let K := 1 + (|H| + |H₀|) * R
  have hn : 1 ≤ K := le_add_of_nonneg_right (by dsimp [R]; positivity)
  have hp : 0 ≤ K := zero_le_one.trans hn
  refine ⟨2 ^ n * K, by positivity, fun θ => ?_⟩
  let t := tint (mesh a.e) S θ
  have all j : 0 < ‖t j‖ := by simp [t, norm_tint]
  let p := fun z : Bool → ℂ => 1 - log (‖z false‖ ^ a.e.val)
  have price : ∀ᶠ z in 𝓝 t, |p z| < R :=
    (price_limit a.e S θ).abs.eventually (gt_mem_nhds (lt_add_one _))
  have atPts : ∀ᶠ z in 𝓝 t, ∀ {D} {X : Type} [Fintype X] [DecidableEq X]
      {g : Matrix X X (Puiseux Bool qbar)}, Knot (a.Steps m V D) n g →
          AbsoluteM σ z g ∧
          log⁺ (opNorm none (evalM σ z g)) ≤ 2 ^ n * K * (D + 1 : ℝ) := by
    filter_upwards [s θ, price] with z hz lo D X _ _ g hg
    have d0 := Nat.cast_nonneg (α := ℝ) D
    obtain ⟨ok, val⟩ := amplify (σ := σ) (z := z) hg
      (one_le_mul_of_one_le_of_one_le hn (show 1 ≤ (D + 1 : ℝ) from le_add_of_nonneg_left d0))
      (by
        intro Y _ _ f hf
        obtain ⟨ab, _, bd⟩ := hz.gate (hf.mono (Nat.zero_le L))
        have eq : fuse (z true) (z false) = z := by funext b; cases b <;> rfl
        rw [eq] at ab bd
        refine ⟨ab, le_exp_of_log_le ((le_max_right 0 _).trans (bd.trans ?_))⟩
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        calc
          _ ≤ ((|H| + |H₀|) * ((D : ℝ)+1)) * R := by
            refine mul_le_mul ?_ lo.le (abs_nonneg _) (by positivity)
            refine (abs_add_le ..).trans ?_
            rw [abs_mul, abs_of_nonneg d0, add_mul]
            exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
              (abs_nonneg _)) (le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_left d0))
          _ ≤ _ := by
            rw [mul_right_comm]
            exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity))
    refine ⟨ok, ?_⟩
    rw [mul_assoc]
    refine (posLog_le_posLog ((show (-1:ℝ) ≤ 0 by norm_num).trans (opNorm_nonneg ..)) val).trans ?_
    rw [posLog_apply, log_exp]
    exact max_le (by positivity) le_rfl
  have swell : Tendsto (fun b : ℝ => b • t) (𝓝[>] 1) (𝓝 t) := by
    nth_rw 2 [← one_smul ℝ t]
    exact (continuousAt_id.smul continuousAt_const).mono_left nhdsWithin_le_nhds
  obtain ⟨b, outside, big⟩ :=
    ((swell.eventually atPts).and (eventually_mem_nhdsWithin)).exists
  change 1 < b at big
  have small : ∀ᶠ z in 𝓝 t, ∀ j, ‖z j‖ < ‖(b • t) j‖ := by
    apply eventually_all.mpr
    intro j
    refine (continuous_apply j).norm.continuousAt.eventually (gt_mem_nhds ?_)
    rw [Pi.smul_apply, norm_smul, norm_of_nonneg (zero_le_one.trans big.le)]
    exact lt_mul_of_one_lt_left (all j) big
  filter_upwards [atPts, small] with z hz sm D X _ _ g hg
  obtain ⟨ok, val⟩ := hz hg
  exact ⟨ok, fun i j => ((outside hg).1 i j).holomorphic sm (ok i j).1, val⟩

/-- Move to a new depth on such sampling surfaces. -/
public theorem Surface.more (surf : Surface m V a L σ S)
    (nn : 0 ≤ S false) (n : ℕ) :
    Surface m V a n σ S := by
  obtain ⟨M, hn, bd⟩ := surf.overtones n
  obtain ⟨_, _, old⟩ := surf.bloom
  refine ⟨surf.ready, 2 * M, 2 * M, fun θ => ?_⟩
  have ev := (price_limit a.e S θ).eventually
    (lt_mem_nhds (show 1/2 < 1 + S false by linarith))
  filter_upwards [ev, old θ, bd θ] with z hz ok est
  refine ⟨ok.safe, ok.diff, ?_⟩
  intro D X _ _ g hg
  obtain ⟨ab, di, val⟩ := est hg
  rw [show fuse (z true) (z false) = z by funext b; cases b <;> rfl]
  refine ⟨ab, di, val.trans ?_⟩
  change 1/2 < 1 - log (‖z false‖ ^ a.e.val) at hz
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hz.le (by positivity))
  exact le_of_eq (by ring)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet
