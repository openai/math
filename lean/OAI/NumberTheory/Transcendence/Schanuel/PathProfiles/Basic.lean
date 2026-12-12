module

public import OAI.NumberTheory.Transcendence.Schanuel.PathProfiles.Density
public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Disc
import Mathlib.Topology.Algebra.Group.Units
import OAI.NumberTheory.Transcendence.Schanuel.Holonomy.Analytic

/-!
# Rescaling the comparison matrix

The degree of a tuple of words is the sum of its lengths. It determines the
diagonal change of basis for the inverse comparison matrix.

Bounds on disks use the scale `H = K √(log K)`. The interpolation scale
`T = K log K` grows faster than `H`, although their logarithms are asymptotic.
Rescaling by `T` makes the horizontal variation tend to zero.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.PathProfiles
open Filter Topology Metric Matrix Holonomy MovingFlags
variable {I : Type} {u : Ultrafilter I} {K S : LogScale u} {α : Type}
variable {p : Pole} {ι : Type} [DecidableEq ι] [Fintype ι] {n N : ℕ}

def basis (u : Ultrafilter I) (n : ℕ) (t : I → Holonomy.Site p ι) :
    GL (Ix n ι) (UltraGerm u ℂ) :=
  linearGerm u (fun i => (cmp n (t i))⁻¹)

/-- Site profile. -/
def day (u : Ultrafilter I) (n : ℕ) (t : I → Holonomy.Site p ι) :
    Profile u (Ix n ι) :=
  paired deg (basis u n t)

section limit
open scoped Matrix.Norms.L2Operator
variable [Fintype α] [DecidableEq α] {d : α → ℕ}

lemma tendsto_move {M : I → GL α ℂ} {x : ℂ} (ne : x ≠ 0)
    {B : Matrix α α ℂ} (lim : Tendsto (fun i => (M i).val) u (𝓝 B))
    (takes : ∀ᶠ i in u, GradedScaling d x (M i).val)
    {r : I → ℝ} (grows : Tendsto r u atTop) :
    Tendsto (fun i => move d (r i) (M i)) u (𝓝 (dil d x)) := by
  apply (Units.isOpenEmbedding_val (R := Matrix α α ℂ)).isEmbedding.tendsto_nhds_iff.mpr
  refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
  simp only [Function.comp_apply,dil_val _ ne]
  by_cases h : d a ≤ d b
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [takes, grows.eventually (eventually_gt_atTop 0)] with i t hi
    exact (takes_move _ (Complex.ofReal_ne_zero.mpr hi.ne') t a b h).symm
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_lt (lt_of_not_ge h)
  rw [diagonal_apply_ne _ (by rintro rfl; exact h le_rfl)]
  have tz : Tendsto (fun i => (r i : ℂ)⁻¹) u (𝓝 0) := by
    simpa using grows.inv_tendsto_atTop.ofReal
  have t := (tz.pow (m+1)).mul (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp lim a) b)
  rw [zero_pow (by omega),zero_mul] at t
  refine t.congr' ?_
  filter_upwards [grows.eventually (eventually_gt_atTop 0)] with i hi
  have hne := Complex.ofReal_ne_zero.mpr hi.ne'
  rw [move_apply _ hne, hm, add_assoc, inv_pow, pow_add _ (d b)]
  field_simp

def mist (K : LogScale u) (i : I) : ℝ := K.height i * √(K.log.height i)
def high (K : LogScale u) (i : I) : ℝ := K.height i * K.log.height i

lemma mist_grows (K : LogScale u) : Tendsto (mist K) u atTop :=
  K.grows.atTop_mul_atTop₀ (Real.tendsto_sqrt_atTop.comp K.log.grows)

lemma high_grows (K : LogScale u) : Tendsto (high K) u atTop :=
  K.grows.atTop_mul_atTop₀ K.log.grows

def ControlledProfile (K : LogScale u) (n : ℕ) (t : I → Holonomy.Site p ι) : Prop :=
  Tendsto (fun i => moving n (high K i) (t i)) u (𝓝 (dil deg tatePeriod))

variable {t : I → Holonomy.Site p ι} {s : Holonomy.Site p ι}

lemma calm (ht : Tendsto t u (𝓝 s)) : ControlledProfile K n t :=
  tendsto_move tatePeriod_ne_zero
    (((continuous_cmp n).tendsto s).comp ht)
    (.of_forall fun _ => gradedScaling_cmp _ _) (high_grows K)

lemma moving_mist (ht : Tendsto t u (𝓝 s)) :
    Tendsto (fun i => moving n (mist K i) (t i)) u (𝓝 (dil deg tatePeriod)) :=
  tendsto_move tatePeriod_ne_zero
    (((continuous_cmp n).tendsto s).comp ht)
    (.of_forall fun _ => gradedScaling_cmp _ _) (mist_grows K)

lemma calm_of_mist {B : ℝ} (b : ∀ᶠ i in u, ‖(moving n (mist K i) (t i)).val‖ ≤ B) :
    ControlledProfile K n t := by
  obtain ⟨M,_,lim⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds'
    (u.map fun i => (moving n (mist K i) (t i)).val)
    (b.mono fun i => mem_closedBall_zero_iff.mpr)
  have pos := (mist_grows K).eventually (eventually_gt_atTop 0)
  have h := tendsto_move tatePeriod_ne_zero (B := M)
    (M := fun i => moving n (mist K i) (t i)) lim
    (pos.mono fun _ hi => takes_moving _ hi.ne' _)
    (r := fun i => √(K.log.height i)) (Real.tendsto_sqrt_atTop.comp K.log.grows)
  refine h.congr' ?_
  filter_upwards [pos, K.log.grows.eventually (eventually_gt_atTop 0)] with i hi pi
  unfold moving
  rw [move_again _ (Complex.ofReal_ne_zero.mpr hi.ne')
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr pi).ne'),
    ← Complex.ofReal_mul]
  simp only [mist, high, mul_assoc, Real.mul_self_sqrt pi.le]

end limit

section horizontal
open scoped Matrix.Norms.Operator

private def spin (t : ℂ → Holonomy.Site p ι) (n) (T : ℝ) (z : ℂ) : GL (Ix n ι) ℂ :=
  dil deg tatePeriod * (moving n T (t z))⁻¹

private lemma horizontal {t : ℂ → Holonomy.Site p ι} (disk : SiteDisk t) {T : ℝ} (ne : T ≠ 0) :
    Interpolation.Horizontal (fun w => deg w) (fun z => (spin t n T z).val) := by
  have analytic z (hz : z ∈ closedBall (0:ℂ) 1) :
      AnalyticAt ℂ (fun w => (spin t n T w).val) z := by
    simp only [spin,Units.val_mul,GeneralLinearGroup.coe_inv]
    apply analyticAt_const.mul
    refine AnalyticAt.op_inv ?_ (moving n T (t z)).isUnit
    unfold moving move
    simp only [Units.val_mul]
    exact (analyticAt_const.mul (analytic_cmp n (disk.2 z hz) (disk.1 z hz))).mul analyticAt_const
  refine ⟨analytic, fun z hz => ?_⟩
  let ω := ((T:ℂ)⁻¹ • omega p n (t z).z (deriv (Holonomy.Site.z ∘ t) z))
  let g w := (spin t n T w).val
  have gd : HasDerivAt g (deriv g z) z := (analytic z hz).differentiableAt.hasDerivAt
  have md : HasDerivAt (fun w => (moving n T (t w)).val) (ω * (moving n T (t z)).val) z :=
    moving_deriv (deriv_cmp n (disk.2 z hz) (disk.1 z hz).differentiableAt.hasDerivAt) ne
  have h := gd.mul md
  have e : (g * (fun w => (moving n T (t w)).val)) = fun _ => (dil deg tatePeriod).val :=
    funext fun _ => by simp [g,spin,mul_assoc]
  rw [e] at h
  have a := h.unique (hasDerivAt_const z _)
  rw [← mul_assoc, ← add_mul, ← zero_mul (moving n T (t z)).val,
      (moving n T (t z)).isUnit.mul_left_inj,
      ← eq_neg_iff_add_eq_zero, ← mul_neg] at a
  change ShiftHomog _ _ _ (_ * deriv g z)
  rw [a, ← GeneralLinearGroup.coe_inv, ← Matrix.mul_assoc]
  unfold g
  rw [Units.inv_mul, Matrix.one_mul]
  unfold ω
  rw [← neg_smul]
  exact (homog_omega ..).smul _

lemma uniform {J : I → Sort*} [∀ i, Nonempty (J i)] {P : ∀ i, J i → Prop}
    (h : ∀ f : ∀ i, J i, ∀ᶠ i in u, P i (f i)) :
    ∀ᶠ i in u, ∀ j, P i j := by
  classical
  exact (h (fun i => Classical.epsilon fun j => ¬ P i j)).mono fun i p j => by
    by_contra bad; exact Classical.epsilon_spec (p := fun j => ¬ P i j) ⟨j,bad⟩ p

private lemma tiny {t : I → ℂ → Holonomy.Site p ι}
    (disk : ∀ᶠ i in u, SiteDisk (t i))
    (calm : ∀ z : DiscPoints I, ControlledProfile K n (fun i => t i (z i))) :
    Interpolation.ShrinkingDisk u (fun w => deg w)
      (fun i z => (spin (t i) n (high K i) z).val) where
  horiz := by
    filter_upwards [disk,(high_grows K).eventually (eventually_gt_atTop 0)] with i hi pi
    exact horizontal hi pi.ne'
  small ε pos := by
    have : Nonempty (closedBall (0:ℂ) 1) := ⟨0,mem_closedBall_self zero_le_one⟩
    apply Eventually.mono (p := fun i => ∀ z : closedBall (0:ℂ) 1,
      dist (spin (t i) n (high K i) z).val 1 ≤ ε)
      _ (fun i h z hz => by rw [← dist_eq_norm]; exact h ⟨z,hz⟩)
    apply uniform
    intro z
    have s : Tendsto (fun i => spin (t i) n (high K i) (z i)) u (𝓝 1) := by
      simpa only [spin,mul_inv_cancel] using (calm z).inv.const_mul (dil deg tatePeriod)
    exact ((Units.continuous_val.tendsto _).comp s).eventually (closedBall_mem_nhds _ pos)

end horizontal

section dial
variable [Fintype α] [DecidableEq α]

lemma dil_eq_beam (d : α → ℕ) (a : ℂˣ) :
    dil d a.val = beam d a :=
  Units.ext (by rw [dil_val _ a.ne_zero, beam_val])

lemma tall_D (d : α → ℕ) :
    K.tall.D d = linearGerm u (fun i => dil d (high K i)) := by
  let x i : ℂˣ := if h : (high K i : ℂ) ≠ 0 then Units.mk0 _ h else 1
  have hx : ∀ᶠ i in u, (x i).val = (high K i : ℂ) := by
    filter_upwards [(high_grows K).eventually (eventually_gt_atTop 0)] with i hi
    unfold x
    rw [dite_eq_left (Complex.ofReal_ne_zero.mpr hi.ne')]
    rfl
  rw [WeightScale.D,K.tall_eq x (hx.mono fun _ e => by rw [e, high, Complex.ofReal_mul]),
      ← linearGerm_beam]
  exact linearGerm_congr (hx.mono fun _ e => by dsimp only; rw [← dil_eq_beam,e])

lemma dress_basis (t : I → Holonomy.Site p ι) :
    K.tall.dress deg (basis u n t) =
      linearGerm u (fun i => (moving n (high K i) (t i))⁻¹) := by
  rw [WeightScale.dress, tall_D, ← linearGerm_inv, basis, ← linearGerm_mul, ← linearGerm_mul]
  exact congrArg _ (funext fun i => move_inv ..)

lemma val_sub {g : I → GL α ℂ} {g₀} (hg : Tendsto g u (𝓝 g₀)) :
    K.All .sub (linearGerm u g).val := by
  intro a b
  have h := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
    ((Units.continuous_val.tendsto g₀).comp hg) a) b
  exact K.sub_of_bounded _ (h.norm.eventually (ge_mem_nhds (lt_add_one _)))

lemma guard_sub {g : I → GL α ℂ} {g₀} (hg : Tendsto g u (𝓝 g₀)) :
    K.Guard .sub (linearGerm u g) :=
  ⟨val_sub hg, by rw [← linearGerm_inv]; exact val_sub hg.inv⟩

variable {t : I → Holonomy.Site p ι}

lemma ControlledProfile.guard (h : ControlledProfile K n t) : K.log.Guard .sub (K.tall.dress deg (basis u n t)) := by
  rw [dress_basis]
  exact guard_sub h.inv

lemma ControlledProfile.tame (h : ControlledProfile K n t) (mid : IntermediateScale K S) (b : ∀ w : Ix n ι, deg w ≤ N) :
    (day u n t).ScaledTame K.tall S N :=
  paired_tame mid b h.guard

lemma lit {T : I → ℂ → Holonomy.Site p ι}
    (mid : IntermediateScale K S) (b : ∀ w : Ix n ι, deg w ≤ N)
    (disk : ∀ᶠ i in u, SiteDisk (T i))
    (calm : ∀ z : DiscPoints I, ControlledProfile K n (fun i => T i (z i))) :
    Interpolable K.tall S N (fun z => day u n (fun i => T i (z i))) := by
  apply Interpolable.paired mid _ b _ ⟨deg,_,tiny disk calm⟩ rfl
    (linearGerm u (fun _ => (dil deg tatePeriod)⁻¹)) (guard_sub tendsto_const_nhds)
  intro z
  rw [dress_basis, HorizontalDisc.see, ← linearGerm_mul]
  exact congrArg _ (funext fun i => (inv_mul_cancel_left _ _).symm)

end dial

lemma day_eq_sampleFrame (t : I → Holonomy.Site p ι) :
    day u n t = {
      wt := deg
      act := sampleFrame u deg (fun i => (cmp n (t i))⁻¹)
      dorm := sampleFrame u deg (fun i => (cmp n (t i))⁻¹)
    } := rfl

open scoped Matrix.Norms.Operator in
lemma tame {t : I → Holonomy.Site p ι} {s} (ht : Tendsto t u (𝓝 s)) (b : ∀ w : Ix n ι, deg w ≤ N) :
    (day u n t).Tame K S N := by
  have h₀ : Tendsto (fun i => cmp n (t i)) u (𝓝 (cmp n s)) :=
    (Units.isOpenEmbedding_val (R := Matrix (Ix n ι) (Ix n ι) ℂ)).isEmbedding.tendsto_nhds_iff.mpr
      (((continuous_cmp n).tendsto s).comp ht)
  have h (r : LogScale u) : r.Guard .sub (basis u n t) := guard_sub h₀.inv
  refine ⟨b,b,b,(h S).toMild.val,(h S).toMild.rev,(h K.log).val,(h K.log).rev, ?_⟩
  intro a b lt
  change seqGerm u (fun i => (cmp n (t i))⁻¹.val a b) = 0
  exact Germ.coe_eq.mpr (.of_forall fun i =>
    ((gradedScaling_cmp n (t i)).inv (mul_inv_cancel₀ tatePeriod_ne_zero)).ge lt)

end OAI.NumberTheory.Transcendence.Schanuel.PathProfiles
