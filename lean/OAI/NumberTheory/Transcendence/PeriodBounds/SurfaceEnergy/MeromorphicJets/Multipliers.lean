module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.Approximation
public import OAI.NumberTheory.Transcendence.Shared.JetMat
public import OAI.NumberTheory.Transcendence.MumfordTate.L.MatSeries
public import OAI.NumberTheory.Transcendence.MatrixApprox.Basic

/-!
# Multiplexing multipliers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

open MatrixApprox
open Line
open Real (exp log)

variable [IsSurface S] {x : S} {z : ℂ}
variable {L : Line S} {f g h : S → ℂ}
variable {ι : Type} {P : ι ⊕ ι → Port S} {s : Seed S (ι ⊕ ι)}
variable {δ η : ℂ} {m n l : ℕ}

def Seed.slide (s : Seed S (ι ⊕ ι)) (P : ι ⊕ ι → Port S)
    (f : ι → S → ℂ) (τ : ι → ι ⊕ ι) (z : ℂ) : Matrix ι ι ℂ :=
  .of fun i j => (f j / s.portFrame (τ i)) (place (P (τ i)) z)

variable [Fintype ι] [DecidableEq ι]

structure SpatialRestriction (s : Seed S (ι ⊕ ι)) (P : ι ⊕ ι → Port S) where
  arm : ι → S → ℂ
  mero j x : s.line.Mero (arm j) x
  b : ℝ
  pos : 0 < b
  H : Sound s (puff P b)
  reg j i : ∀ x ∈ (puff P b i).disk, s.line.Regular (arm j) x
  unit : ∀ z, ‖z‖ ≤ exp b → IsUnit (s.slide P arm Sum.inr z)

open scoped Matrix.Norms.Operator in
lemma unit_open : IsOpen {x : Matrix ι ι ℂ | IsUnit x} := Units.isOpen

open scoped Matrix.Norms.Elementwise in
lemma Sound.shutter_approx [CompactSpace S] (H : Sound s P) {d : ℝ} (hd : 0 < d) :
    ∃ b ∈ Ioo 0 d, ∀ δ > 0, ∃ M : SpatialRestriction s P, M.b = b ∧
      ∀ z, ‖z‖ ≤ exp b → ∀ i j, ‖(s.slide P M.arm Sum.inr z-1) i j‖ ≤ δ := by
  obtain ⟨ε,hε,u⟩ := nhds_basis_closedBall.mem_iff.mp
    ((unit_open (ι := ι)).mem_nhds (x := 1) isUnit_one)
  obtain ⟨D⟩ := H.shade
  obtain ⟨b,hb,h⟩ := exists_between (lt_min D.pos hd)
  have ⟨h,h'⟩ := lt_min_iff.mp h
  refine ⟨b,⟨hb,h'⟩,fun δ hδ => ?_⟩
  choose f m hr using fun j => D.stencil h (.inr j) (lt_min hε hδ)
  have near z (hz : ‖z‖ ≤ exp b) (i j : ι) :
      ‖(s.slide P f Sum.inr z - 1) i j‖ ≤ min ε δ := by
    simpa [Matrix.one_apply,Seed.slide] using (hr j (.inr i) _ (placeDisk _ hz)).2
  refine ⟨⟨f,m,b,hb,D.H.puff_down h.le,fun j i x hx => (hr j i x hx).1,
    fun z hz => u ?_⟩,rfl,fun z hz i j => le_of_le_min_right (near z hz i j)⟩
  rw [mem_closedBall,dist_eq_norm, Matrix.norm_le_iff hε.le]
  exact fun i j => le_of_le_min_left (near z hz i j)

lemma Sound.shutter [CompactSpace S] (H : Sound s P) : Nonempty (SpatialRestriction s P) := by
  obtain ⟨_,_,h⟩ := H.shutter_approx zero_lt_one
  obtain ⟨M, _⟩ := h 1 zero_lt_one
  exact ⟨M⟩

namespace SpatialRestriction

open OAI.NumberTheory.Transcendence.MumfordTate.L
open scoped Matrix.Norms.Operator

variable (D : SpatialRestriction s P)

lemma an (τ : ι → ι ⊕ ι) :
    AnalyticOnNhd ℂ (s.slide P D.arm τ) (closedBall 0 (exp D.b)) := by
  rintro z hz
  have hz : ‖z‖ ≤ exp D.b := by simpa using hz
  exact Matrix.analyticAt_op_iff.mpr fun i j =>
    ((D.H.good.frame _ _ (placeDisk _ hz)).read _
      (diskDeck (D.H.legal.sound _) hz)).mp
      (D.reg j (τ i) _ (placeDisk _ hz))

lemma inv_an :
    AnalyticOnNhd ℂ (fun z => (s.slide P D.arm Sum.inr z)⁻¹)
      (closedBall 0 (exp D.b)) :=
  fun z hz => (D.an Sum.inr z hz).op_inv (D.unit z (by simpa using hz))

abbrev bundle (δ : ℂ) (l : ℕ) :=
  (jetMat l (matSeries δ (s.slide P D.arm Sum.inl))).submatrix
    (Prod.map id Fin.rev) id

abbrev lock (η : ℂ) (m : ℕ) :=
  jetMat m (matSeries η (s.slide P D.arm Sum.inr))

abbrev unlock (η : ℂ) (m : ℕ) :=
  jetMat m (matSeries η (fun z => (s.slide P D.arm Sum.inr z)⁻¹))

lemma unlock_lock (hη : ‖η‖ ≤ 1) (m : ℕ) : D.unlock η m * D.lock η m = 1 := by
  have h : η ∈ ball 0 (exp D.b) := by
    simpa using hη.trans_lt (Real.one_lt_exp_iff.mpr D.pos)
  have hc := ball_subset_closedBall h
  rw [unlock, lock, ← jetMat_mul, ← matSeries_mul (D.inv_an η hc)
    (D.an Sum.inr η hc), matSeries_congr (f' := fun _ => 1), matSeries_one, jetMat_one]
  filter_upwards [isOpen_ball.eventually_mem h] with z hz
  exact Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp
    (D.unit z (by simpa using ball_subset_closedBall hz)))

omit [DecidableEq ι] in
lemma jet_cost {R : ℝ} {F : ℂ → Matrix ι ι ℂ}
    (h : AnalyticOnNhd ℂ F (closedBall 0 R)) :
    ∃ c, ∀ z : ℂ, ‖z‖ ≤ R - 1 → ∀ n, MatSmall c (jetMat n (matSeries z F)) := by
  obtain ⟨C,hC,hb⟩ := compact_bound (isCompact_closedBall ..) h.continuousOn.norm
  refine ⟨log C, fun z hz n i j => ?_⟩
  rw [jetMat_apply, Real.exp_log hC]
  split
  · have sub : closedBall z 1 ⊆ closedBall 0 R :=
      closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith)
    have := norm_matSeries_coeff_le zero_lt_one (h.mono sub)
      (fun t ht => hb t (sub (sphere_subset_closedBall ht))) (i.2.val-j.2.val)
    rw [one_pow, div_one] at this
    exact this.trans' (Matrix.entry_le_opNorm
      ((matSeries z F).map (PowerSeries.coeff (i.2.val - j.2.val))) i.1 j.1)
  · simpa using hC.le

lemma cost :
    ∃ c, ∀ z : ℂ, ‖z‖ ≤ exp D.b - 1 → ∀ n,
      MatSmall c (D.bundle z n) ∧ MatSmall c (D.unlock z n) := by
  obtain ⟨a,ha⟩ := jet_cost (D.an Sum.inl)
  obtain ⟨b,hb⟩ := jet_cost D.inv_an
  exact ⟨max a b, fun z hz n => ⟨fun _ _ => (ha z hz n).mono (le_max_left ..) _ _,
    (hb z hz n).mono (le_max_right ..)⟩⟩

end SpatialRestriction

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
