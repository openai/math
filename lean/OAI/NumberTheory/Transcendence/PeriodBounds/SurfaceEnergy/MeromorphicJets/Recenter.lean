module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.SmallShifts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.ExtensionRank
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.LaurentGraph
public import OAI.NumberTheory.Transcendence.MatrixApprox.Coords

/-!
# Recenter columns
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

open Line
open Real (exp log)

variable [IsSurface S] {x : S} {z : ℂ}
variable {L : Line S} {f g h : S → ℂ}
variable {κ : Type} {P : κ → Port S} {s : Seed S κ} {i j : κ}

open scoped Kronecker
open MatrixApprox

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {o t : ι → κ} {δ η : ℂ} {m l n : ℕ}

abbrev skid (ι : Type) [DecidableEq ι] (z : ℂ) (m n : ℕ) :=
  (1 : Matrix ι ι ℂ) ⊗ₖ translateMat m n z

lemma skid_cancel (z : ℂ) (h : m ≤ n) : skid ι z m n * skid ι (-z) n m = 1 := by
  simp [skid,← Matrix.mul_kronecker_mul,translateMat_mul h]

omit [Fintype ι] in
lemma skid_cost {p : ℕ} {a : ℝ} (hz : ‖z‖ ≤ a) (m : ℕ) (hn : n ≤ p) :
    MatSmall (a*p) (skid ι z m n) :=
  (MatSmall.one.kronecker (skew_cost m n z)).mono (by
    have := (norm_nonneg z).trans hz
    rw [zero_add]; gcongr)

lemma pay_constant {a : ℝ} (ha : 0 < a) (b : ℝ) : ∀ᶠ n : ℕ in atTop, b ≤ a*n :=
  (tendsto_natCast_atTop_atTop.const_mul_atTop ha).eventually (eventually_ge_atTop b)

lemma pay_card (ι : Type) [Fintype ι] {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ m ≤ n, log (Fintype.card (ι × Fin m)) ≤ a*n := by
  filter_upwards [pay_constant (pow_pos ha 2) (2 * Fintype.card ι)] with n hn m hm
  rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card (ι × Fin m))).eq_or_lt with e|e
  · rw [← e, Real.log_zero]
    positivity
  refine (Real.log_le_iff_le_exp e).mpr ?_
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  apply le_trans _ (Real.quadratic_le_exp_of_nonneg (by positivity))
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (by positivity)).trans
    (by nlinarith [mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) n)])

namespace Sound

variable [CompactSpace S] (H : Sound s P)
include H

omit [Fintype ι] [DecidableEq ι] in
lemma cross_dual (hne : ∀ i j, o i ≠ t j)
    (hη : ‖η‖ ≤ 1) (hδ : ‖δ‖ ≤ 1) (m l : ℕ) :
    (s.dual P).cross P t o δ η l m = -(s.cross P o t η δ m l).transpose := by
  ext ⟨j,l⟩ ⟨i,m⟩
  rw [Matrix.neg_apply, ← add_eq_zero_iff_eq_neg]
  exact (s.duality P).line.recip (H.ch _ hδ) (H.fr _ hδ) (H.ch _ hη) (H.fr _ hη)
    (fun eq => (H.slots_ne (hne i j) hη hδ eq.symm).elim)
    (H.col _ hδ l) ((H.dual (s.duality P)).col _ hη m)

variable [Finite κ]

lemma skew_bound (hne : ∀ i j, o i ≠ t j) {K : ℝ} (hK : 0 ≤ K) :
    ∃ r ∈ Ioc (0 : ℝ) 1, ∀ᶠ n : ℕ in atTop,
      ∀ (η δ : ℂ), ‖η‖ ≤ r → ‖δ‖ ≤ r → ∀ m l, 2*m ≤ n →
        MatSmall (-K*n) (s.cross P o t η δ m l - skid ι η m n * s.cross P o t 0 δ n l) := by
  obtain ⟨D⟩ := H.shade
  let b := log (D.C*D.C)
  refine ⟨min D.η (exp (-2*(K+1)-4)),
    ⟨lt_min D.tiny.1 (Real.exp_pos _), (min_le_left ..).trans D.tiny.2⟩, ?_⟩
  filter_upwards [pay_constant zero_lt_one (b + log 2)] with n hn η δ hη hδ m l hm
  rw [le_min_iff] at hη hδ
  rintro ⟨i,k⟩ ⟨j,u⟩
  rw [Matrix.sub_apply,skid,weave_mul]
  simp only [Seed.cross,Matrix.of_apply,
    H.bar_taylor (hne i j) (hη.1.trans D.tiny.2) (hδ.1.trans D.tiny.2),
    H.bar_taylor (hne i j) (z := 0) (by simp) (hδ.1.trans D.tiny.2)]
  let f := s.word P (o i) (s.column P (t j) δ u)
  have hf (w) (hw : w ∈ closedBall 0 1) :
      AnalyticAt ℂ f w ∧ ‖f w‖ ≤ exp b := by
    have hw' : ‖w‖ ≤ D.R := le_trans (by simpa using hw) D.one_lt.le
    rw [show exp b = _ from Real.exp_log (mul_pos D.cp D.cp)]
    exact D.read _ hw' ((D.shield _ _ hδ.1 u).2 _
      (disjoint_left.mp (D.H.legal.disjoint (hne i j)) (placeDisk _ hw')))
  have ha : AnalyticOnNhd ℂ f (closedBall 0 1) := fun w hw => (hf w hw).1
  refine (skew_tail (ha.differentiableOn.diffContOnCl_ball Subset.rfl)
    (fun w hw => (hf w (sphere_subset_closedBall hw)).2) hm (by positivity) hη.2 k).trans ?_
  rw [← Real.exp_log (show 0 < (2 : ℝ) by norm_num), ← Real.exp_add, Real.exp_le_exp]
  linarith only [hn]

lemma skew_out (hne : ∀ i j, o i ≠ t j) {K : ℝ} (hK : 0 ≤ K) :
    ∃ r ∈ Ioc (0 : ℝ) 1, ∀ᶠ n : ℕ in atTop,
      ∀ (η δ : ℂ), ‖η‖ ≤ r → ‖δ‖ ≤ r → ∀ m l, 2*m ≤ n →
        ∃ E, MatSmall (-K*n) E ∧
          s.cross P o t η δ m l = skid ι η m n * (s.cross P o t 0 δ n l + E) := by
  obtain ⟨r,hr,ev⟩ := H.skew_bound hne (K := K+2) (by positivity)
  refine ⟨r,hr,?_⟩
  filter_upwards [ev,pay_card ι zero_lt_one] with n hn pc η δ hη hδ m l hm
  have h : m ≤ n := by omega
  have hb : ‖-η‖ ≤ 1 := by rw [norm_neg]; exact hη.trans hr.2
  refine ⟨_, ((skid_cost hb n h).mul (hn η δ hη hδ m l hm)).mono (by linarith only [pc m h]), ?_⟩
  rw [Matrix.mul_add, ← Matrix.mul_assoc, skid_cancel _ h, Matrix.one_mul, add_sub_cancel]

lemma skew_in (hne : ∀ i j, o i ≠ t j) {K : ℝ} (hK : 0 ≤ K) :
    ∃ r ∈ Ioc (0 : ℝ) 1, ∀ᶠ n : ℕ in atTop,
      ∀ (δ : ℂ), ‖δ‖ ≤ r → ∀ l, 2*l ≤ n →
        ∃ E, MatSmall (-K*n) E ∧
          s.cross P o t 0 δ n l = (s.cross P o t 0 0 n n + E) * (skid ι δ l n).transpose := by
  obtain ⟨r,hr,ev⟩ := (H.dual (s.duality P)).skew_out (fun i j => (hne j i).symm) hK
  refine ⟨r,hr,?_⟩
  filter_upwards [ev] with n hn δ hδ l hl
  obtain ⟨E,hE,eq⟩ := hn δ 0 hδ (by simpa using hr.1.le) l n hl
  refine ⟨_, hE.transpose.neg, ?_⟩
  rw [H.cross_dual hne (by simp) (hδ.trans hr.2), H.cross_dual hne (by simp) (by simp)] at eq
  have := congrArg (fun A => -A.transpose) eq
  simpa [← Matrix.neg_mul,add_comm] using this

lemma skew (hne : ∀ i j, o i ≠ t j) {K : ℝ} (hK : 0 ≤ K) :
    ∃ r ∈ Ioc (0 : ℝ) 1, ∀ᶠ n : ℕ in atTop,
      ∀ (η δ : ℂ), ‖η‖ ≤ r → ‖δ‖ ≤ r → ∀ m l, 2*m ≤ n → 2*l ≤ n →
        ∃ E, MatSmall (-K*n) E ∧
          s.cross P o t η δ m l = skid ι η m n *
            (s.cross P o t 0 0 n n + E) * (skid ι δ l n).transpose := by
  have hk : 0 ≤ K + 3 := by positivity
  obtain ⟨a,ha,ev⟩ := H.skew_out hne hk
  obtain ⟨b,hb,ev'⟩ := H.skew_in hne hk
  refine ⟨min a b, ⟨lt_min ha.1 hb.1,(min_le_left ..).trans ha.2⟩,?_⟩
  filter_upwards [ev,ev',pay_card ι zero_lt_one,pay_constant zero_lt_one 1]
    with n h₁ h₂ pc pn η δ hη hδ m l hm hl
  rw [le_min_iff] at hη hδ
  obtain ⟨A,hA,eqA⟩ := h₁ η δ hη.1 hδ.1 m l hm
  obtain ⟨B,hB,eqB⟩ := h₂ δ hδ.2 l hl
  have h : l ≤ n := by omega
  have hd : ‖-δ‖ ≤ 1 := by rw [norm_neg]; exact hδ.1.trans ha.2
  refine ⟨_,(hB.add (hA.mul (skid_cost hd n h).transpose)).mono ?_,?_⟩
  · rw [← le_sub_iff_add_le]
    exact max_le (by linarith only [pn]) (by linarith only [pn,pc l h])
  · rw [Matrix.mul_assoc, ← add_assoc, Matrix.add_mul, ← eqB, Matrix.mul_assoc A,
      ← Matrix.transpose_mul, skid_cancel _ h, Matrix.transpose_one, Matrix.mul_one, ← eqA]

end Sound

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
