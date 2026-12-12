module

public import OAI.NumberTheory.Transcendence.Schanuel.PhaseTest.Attainment
public import OAI.NumberTheory.Transcendence.Schanuel.PhaseTest.CenterBound
public import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.LocalBound
import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Grading

/-!
# Phase bounds from disk decoding

A small phase bound and regularity yield a mean square comparison along
analytic disks. Separated corrections admit refinements with controlled
entropy. Applying the comparison to these refinements proves the bound
for a lattice code and the simultaneous bounds on tensor powers.
-/

@[expose] public section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.PhaseTest

open OAI.Analysis.FiniteMean

open CAT StateSpace Circuit Real
open scoped Alphabet

variable {A : StateSpace} {X S : Type} [Alphabet X] {C k : ℝ}

/-- Required small-fee estimate and regularity, at one layer. -/
structure SmallPhaseBound (T : MatrixAction A k C) (F : ℝ) : Prop where
  fine {X : Type} [Alphabet X] {x : A X} (hx : Lower 0 x)
    (q : X → ℂ) (hq : ∀ i, ‖q i‖ ≤ phaseRadius k) : T.pay x q ≤ F
  soft {X Q : Type} [Alphabet X] [Alphabet Q] [Fintype Q] [DecidableEq Q]
    {x : A X} (hx : Lower 0 x) : MatrixAction.Soft (Q := Q) (T.bill x 1)

def UniformPhaseBound : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∃ F : ℝ, ∀ {A : StateSpace} {k : ℝ} (T : MatrixAction A k C), SmallPhaseBound T F

variable {T : MatrixAction A k C} {F : ℝ}

/-- W comparison in mean square for a query continued by a perturbation. -/
theorem SmallPhaseBound.phaseCost_center_le (aid : SmallPhaseBound T F) (u : C(Circle, A X)) (q : X → ℂ)
    (hu : ∀ z, Lower 0 (u z)) {B B' : ℝ} (v : DiskPerturbation X B)
    {f : Circle → ℝ} (h : CircleIntegralBound f B')
    (hle : ∀ z : Circle, T.pay (u z) (fun i => q i + v.d z i) ^ 2 ≤ f z) :
    T.pay (wCenter u) q ^ 2 ≤ B' := by
  let p z i := q i + v.d z i
  have hol (i) : AnalyticOnNhd ℂ (fun z => p z i) (Metric.closedBall 0 1) :=
    analyticOnNhd_const.add (v.hol i)
  have bn : 0 ≤ B' := (MeasureTheory.integral_nonneg
    (fun z => (sq_nonneg _).trans (hle z))).trans h.le
  apply (le_sqrt (T.pay_nonneg ..) bn).mp
  refine T.pay_le ?_
  intro Q _ _ _ w hw
  obtain ⟨ct, le⟩ := T.fee_holo 1 w u (fun z => aid.soft (hu z)) p
    (fun i => (hol i).continuousOn)
    (fun i => (hol i).differentiableOn.mono Metric.ball_subset_closedBall)
  rw [show p 0 = q by ext i; simp [p, v.zero]] at le
  exact le_sqrt_of_sq_le (h.sq ct
    (fun z => (pow_le_pow_left₀ (T.fee_nonneg ..) (T.fee_le_pay _ _ hw) 2).trans (hle z))
    (T.fee_nonneg ..) le)

theorem convex_pay_sq (T : MatrixAction A k C) (q : X → ℂ) (B : ℝ) :
    Geoconvex {x : A X | T.pay x q ^ 2 ≤ B} := by
  intro a ha b hb t
  rw [Set.mem_ofPred] at ha hb ⊢
  have bn := (sq_nonneg _).trans ha
  apply (le_sqrt (T.pay_nonneg ..) bn).mp
  exact (T.pay_chord _ _ _ t).trans ((add_le_add
    (mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le ha) (sub_nonneg.mpr t.prop.2))
    (mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le hb) t.prop.1)).trans_eq (by ring))

variable {s : X → S} {q d : X → ℂ}

/-- Drift cost at a resolving reading. -/
theorem pay_read_sq_le (T : MatrixAction A k C) (h : Refines s q) :
    T.pay (A.read s 1) q ^ 2 ≤ 2 * meanSq q := by
  let := Fintype.ofFinite X
  refine (le_sqrt (T.pay_nonneg ..) (mul_nonneg zero_le_two (meanSq_nonneg _))).mp (T.pay_le ?_)
  intro Q _ _ _ w hw
  rw [T.fee_read s zero_le_one w h 1, meanSq_eq]
  exact le_sqrt_of_sq_le (T.fee_anchor_sq 1 hw q)

private theorem three {a b c d : ℝ} (ha : 0 ≤ a) (h : a ≤ b + c + 2*d) :
    a^2 ≤ 3*b^2 + 3*c^2 + 12*d^2 := by
  nlinarith [sq_nonneg (b-c), sq_nonneg (b - 2*d), sq_nonneg (c - 2*d),
    pow_le_pow_left₀ ha h 2]

theorem pay_read_le (T : MatrixAction A k C) (s : X → S) (q : X → ℂ) :
    T.pay (A.read s 1) q ^ 2 ≤ 6 * meanSq q + 12 * width X := by
  have h := T.pay_dist (A.read s 1) (A.read id 1) q
  rw [dist_comm] at h
  refine (three (c := 0) (T.pay_nonneg ..) (by rwa [add_zero])).trans ?_
  rw [A.dist_read_of_refines .id zero_le_one, shannon_id]
  linarith [shannon_nonneg s, pay_read_sq_le T (q := q) .id]

def phaseCost (F : ℝ) : ℝ := 3*F^2 + 2000

theorem phaseCost_nonneg : 0 ≤ phaseCost F := by unfold phaseCost; positivity

omit [Alphabet X] in
lemma geoconvex_lower [StateSpace.ControlLaw] : Geoconvex {x : A X | Lower 0 x} :=
  fun _ a _ b => Lower.chord a b

section FiberSeparated

variable [StateSpace.ControlLaw]

/-- A separated approximation to `q` bounds its phase cost at the reading. -/
theorem SmallPhaseBound.phaseCost_le (aid : SmallPhaseBound T F) (h : FiberSeparated s d (1/2))
    (near : meanSq (fun i => q i - d i) ≤ 4 * phaseRadius k ^ 2) :
    T.pay (A.read s 1) q ^ 2 ≤ phaseCost F + 400 * meanSq q := by
  obtain ⟨_, t, p, r, r', hp, e⟩ :=
    h.resolve (phaseRadius_pos k) (phaseRadius_le_one T.one_le_k) near
  have f := aid.fine (lower_read A t zero_le_one) (q - p) hp
  have add : T.pay (A.read t 1) q ≤ F + T.pay (A.read t 1) p := by
    simpa using (T.pay_add (A.read t 1) (q - p) p).trans (add_le_add f le_rfl)
  have g := T.pay_dist (A.read s 1) (A.read t 1) q
  rw [dist_comm] at g
  refine (three (T.pay_nonneg ..) (g.trans (add_le_add add le_rfl))).trans ?_
  rw [A.dist_read_of_refines r zero_le_one]
  have : meanSq (fun i => q i - p i) ≤ 1 :=
    (meanSq_le hp).trans (pow_le_one₀ (phaseRadius_pos k).le (phaseRadius_le_one T.one_le_k))
  unfold phaseCost
  linarith [meanSq_cmp q p, pay_read_sq_le T r', meanSq_nonneg q]

theorem DiskDecodable.lower {x : A X} {p : X → ℂ} {B ρ} (h : DiskDecodable x s p B ρ) :
    Lower 0 x :=
  h.mem geoconvex_lower lower_wCenter (fun _ t _ => lower_read A t zero_le_one)

/-- A disk approximation and a separated correction bound the phase cost. -/
theorem DiskDecodable.phaseCost_le {x : A X} {p : X → ℂ} {B} (h : DiskDecodable x s p B (phaseRadius k ^ 2))
    (aid : SmallPhaseBound T F) (hd : FiberSeparated s d (1/2))
    (near : meanSq (fun i => q i - p i - d i) ≤ phaseRadius k ^ 2) :
    T.pay x q ^ 2 ≤ phaseCost F + 400 * (2 * (meanSq q + B)) := by
  obtain ⟨v, u, rfl, hu⟩ := h
  refine aid.phaseCost_center_le u q (fun z =>
    hu z _ geoconvex_lower (fun _ t _ _ _ _ => lower_read A t zero_le_one)) v
    ((CircleIntegralBound.const _).add ((v.add_integral_bound q).mul (by norm_num))) fun z =>
      hu z _ (convex_pay_sq T _ _) ?_
  intro _ t d' r r' m
  refine aid.phaseCost_le (d := fun i => d i + d' i) ?_ ?_
  · intro i j e
    simpa only [r' e, ne_eq, add_left_inj, dist_add_right] using hd i j (r e)
  · have eq (i : X) :
        q i + v.d z i - (d i + d' i) =
          (q i - p i - d i) + (p i + v.d z i - d' i) := by ring
    simp only [eq]
    exact (meanSq_add ..).trans (by linarith)

end FiberSeparated

/-! ## PhaseAttainment -/

/-- Arbitrary finite tensor of states with disk decoding. -/
theorem DiskDecodable.pi {ι : Type} [f : Fintype ι] {Y S : ι → Type} [∀ i, Alphabet (Y i)]
    {x : ∀ i, A (Y i)} {s : ∀ i, Y i → S i} {p : ∀ i, Y i → ℂ} {B ρ : ι → ℝ}
    (h : ∀ i, DiskDecodable (x i) (s i) (p i) (B i) (ρ i)) :
    DiskDecodable (packPi x) (fun y i => s i (y i)) (fun y => ∑ i, p i (y i)) (∑ i, B i) (∑ i, ρ i) := by
  induction ι, f using nary_induction with
  | empty =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    rw [Subsingleton.elim (packPi x) (A.read _ 1)]
    exact .read A .const
  | peel ι i ih =>
    simp only [Fintype.sum_eq_add_sum_subtype_ne _ i]
    rw [packPi_splitAt x i]
    refine (((h i).prod (ih (fun j => h j))).reindex _).coarsen ?_
    exact fun _ _ e => (Equiv.piSplitAt i S).injective e

theorem PhaseAttainment.of_estimates [StateSpace.Facts] (ell : DiskExit.Elliptic) (small : UniformPhaseBound) :
    PhaseAttainment := by
  intro C c
  obtain ⟨B, b, hb⟩ := exists_diskDecodable ell
  obtain ⟨F, hf⟩ := small C c
  let K := phaseCost F + 800 * (64+B) + 1
  have tol : 0 ≤ phaseCost F := phaseCost_nonneg
  refine ⟨K, by unfold K; linarith, ?_⟩
  have ok (t m : ℝ) (h : t ^ 2 ≤ phaseCost F + 400 * (2 * (m + B))) (hm : m ≤ 8 ^ 2) :
      t ≤ K := by
    unfold K
    linarith [sq_nonneg (t - 1/2)]
  intro A k T X _ p hp
  let s (_ : X) := ()
  obtain ⟨x, hx, len⟩ := hb A T.one_le_k le_rfl s p
  simp only [one_pow, div_one] at hx
  simp [s] at len
  have l : A.length x ≤ log k + K := by
    unfold K
    linarith [meanSq_le hp]
  refine ⟨x, hx.lower, ?_, l, ?_, ?_⟩
  · have : A.anchor X 0 = A.read s 1 := by
      simpa [s] using A.dist_read_sq s le_rfl zero_le_one
    rw [this]
    exact hx.dist_sq.trans ((sub_le_self _ (shannon_nonneg s)).trans l)
  · refine ok _ _ (hx.phaseCost_le (hf T) (d := fun _ => 0) ?_ ?_) (meanSq_le hp)
    · exact fun _ _ _ h => (h rfl).elim
    · simp only [sub_self, meanSq_zero]
      exact sq_nonneg _
  · intro ι _ a ha q hq d hd near
    have mul {C : ℝ} (h : 0 ≤ C) : ∑ i, ‖a i‖ ^ 2 * C ≤ C := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left h ha
    have h := (DiskDecodable.pi (fun i => hx.scale (a i))).mono (mul b) (mul (sq_nonneg _))
    exact ok _ _ (h.phaseCost_le (hf T) (fun y z _ => hd y z) (meanSq_le near)) (meanSq_le hq)

/-! ## Phase bound for lattice codes -/

open EllipticTwist DiskExit
open scoped UpperHalfPlane

theorem LatticeCode.pay_sq [StateSpace.ControlLaw] {Z L : Type} {τ : ℍ} {x : Z → ℂ}
    {α : ℂ} {i : X → Z} {read : (Z → IntRow) → X → S} {step : X → L}
    {q₀ : X → ℂ} {D r B ε : ℝ}
    (h : LatticeCode τ x α i read step q₀ D)
    (aid : SmallPhaseBound T F) (P : SimultaneousExit Z τ r x B ε)
    (hα : ‖α‖ * 2 * r ≤ phaseRadius k) (near : ∀ y, ‖q y - q₀ y‖ ≤ phaseRadius k) :
    T.pay (readCenter A P read) q ^ 2 ≤ phaseCost F +
      400 * (2 * (meanSq q + ‖α‖^2 * B)) + 48 * width X * ε := by
  have w := width_nonneg X
  have a : CircleIntegralBound P.q ε := ⟨P.continuous_q, P.small⟩
  let v := scaledPerturbation P α i
  refine aid.phaseCost_center_le _ _ (fun _ => P.loop_mem geoconvex_lower
    (fun _ => lower_read A _ zero_le_one)
    (fun _ => lower_read A _ zero_le_one)) v
    (((CircleIntegralBound.const _).add ((v.add_integral_bound q).mul (by norm_num))).add (a.mul (by positivity)))
    (fun z => P.loop_mem (convex_pay_sq T _ _) ?_ ?_)
  · intro hz
    have := P.nonneg z
    rw [Set.mem_ofPred]
    refine le_add_of_le_of_nonneg (aid.phaseCost_le (h.packed _) ?_) (by positivity)
    refine (meanSq_le (C := phaseRadius k + phaseRadius k) ?_).trans_eq (by ring)
    intro y
    refine (norm_sub_le_norm_sub_add_norm_sub _ (q₀ y + v.d z y) _).trans ?_
    rw [add_sub_add_right_eq_sub]
    exact add_le_add (near y) ((scaledPerturbation_near P α i q₀ hz y).trans hα)
  · intro hz
    rw [Set.mem_ofPred]
    refine (pay_read_le T _ _).trans (add_le_add ?_ ?_)
    · linarith [meanSq_nonneg (fun y => q y + v.d z y), phaseCost_nonneg (F := F)]
    · nlinarith only [w, hz]

theorem CenterEstimate.of_estimates [StateSpace.Facts] (small : UniformPhaseBound) : CenterEstimate := by
  intro C c
  obtain ⟨F, aid⟩ := small C c
  let V := phaseCost F + 800 * 64
  have tol : 0 ≤ phaseCost F := phaseCost_nonneg
  have v : 160 ≤ √V := le_sqrt_of_sq_le (by unfold V; linarith)
  refine ⟨√V, by linarith, ?_⟩
  intro A k T X Y S L _ τ x α i read step q₀ D h r B ε P hα q hq near
  have t := phaseRadius_le_one T.one_le_k
  refine ⟨readCenter_mem P read geoconvex_lower lower_wCenter (fun _ => lower_read A _ zero_le_one), ?_, ?_⟩
  · refine (h.dist_le A P (hα.trans t) ?_).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right v (sqrt_nonneg _)))
    intro y
    have := norm_sub_le (q y) (q y - q₀ y)
    rw [sub_sub_cancel] at this
    linarith [hq y, (near y).trans t]
  · have b := (scaledPerturbation P α i).nonneg
    have w := mul_nonneg (width_nonneg Y) (exit_error_nonneg P)
    rw [← sqrt_mul (by unfold V; positivity)]
    apply le_sqrt_of_sq_le
    refine (h.pay_sq (aid T) P hα near).trans ?_
    unfold V
    nlinarith only [tol, b, w, meanSq_le hq]

theorem UniformPhaseBound.of_estimates [MatrixAction.LocalBound] : UniformPhaseBound := by
  intro C _
  have z : |(0:ℝ)| ≤ 2 := by norm_num
  have o : |(1:ℝ)| ≤ 2 := by norm_num
  exact ⟨MatrixAction.diskBound C, fun T =>
    { fine := fun hx _ h => T.pay_le fun hw =>
        MatrixAction.LocalBound.tiny_fee T z o hx.switchable hw h
      soft := fun hx => MatrixAction.LocalBound.soft T z o hx.switchable }⟩

end OAI.NumberTheory.Transcendence.Schanuel.PhaseTest
