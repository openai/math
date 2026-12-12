module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.JetBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.BoundaryJets

/-!
# Recovering scope jets from the graph at any one collar, and back

consolidating with
JetWidths.Passage (cf. Wave's rewind-band strategy; credits there).
Move `taylorCoefficient_zpow` here and use taylorCoefficient_cost; then deduce laur_edge.
For mode bounds cf. Wage and Trap.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths

open Filter Metric OAI.Analysis
open scoped Topology
open Real (exp)

lemma taylorCoefficient_zpow {σ : ℝ} (hσ : 0 < σ) :
    ∃ D > 0, ∀ (t : ℝ), 0 ≤ t → ∀ (m : ℤ) (j : ℕ) (z : ℂ),
      ‖z‖ ≤ exp t → (m < 0 → exp t ≤ ‖z‖) →
      ‖taylorCoefficient z j (fun w => w^m)‖ ≤ exp (t * m + σ * |(m:ℝ)| + D*j) := by
  have a : 0 < 1 - exp (-σ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have b : 0 < exp σ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hσ)
  obtain ⟨D,hD,r⟩ : ∃ D > 0, exp (-D) ≤ min (1 - exp (-σ)) (exp σ - 1) :=
    ((eventually_gt_atTop 0).and (Real.tendsto_exp_neg_atTop_nhds_zero.eventually
      (eventually_le_nhds (lt_min a b)))).exists
  refine ⟨D,hD,fun t ht m j z hz hz' => ?_⟩
  have ht' := Real.one_le_exp ht
  have point (w : ℂ) (hw : w ∈ closedBall z (exp (-D))) :
      AnalyticAt ℂ (fun w => w^m) w ∧ ‖w^m‖ ≤ exp (t * m + σ * |(m:ℝ)|) := by
    rw [mem_closedBall] at hw
    rcases le_or_gt 0 m with h|h
    · lift m to ℕ using h
      have up : ‖w‖ ≤ exp (t + σ) := by
        rw [Real.exp_add]
        have g := norm_sub_norm_le w z
        rw [← dist_eq_norm] at g
        linarith [le_min_iff.mp r |>.2, mul_le_mul_of_nonneg_right ht' b.le]
      simp only [zpow_natCast, Int.cast_natCast]
      refine ⟨analyticAt_id.fun_pow _, ?_⟩
      rw [norm_pow, abs_of_nonneg (by positivity), ← add_mul, mul_comm, Real.exp_nat_mul]
      gcongr
    · have down : exp (t + -σ) ≤ ‖w‖ := by
        rw [Real.exp_add]
        have g := norm_sub_norm_le z w
        rw [← dist_eq_norm, dist_comm] at g
        linarith [(le_min_iff.mp r).1, mul_le_mul_of_nonneg_right ht' a.le, hz' h]
      refine ⟨analyticAt_id.fun_zpow (norm_pos_iff.mp ((Real.exp_pos _).trans_le down)), ?_⟩
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = -(n:ℤ) := ⟨m.natAbs, by omega⟩
      rw [zpow_neg, zpow_natCast, norm_inv, norm_pow, Int.cast_neg, Int.cast_natCast, abs_neg,
        abs_of_nonneg (by positivity), show t * -(n:ℝ) + σ * n = -(n * (t + -σ)) by ring,
        Real.exp_neg, Real.exp_nat_mul]
      gcongr
  simpa using MeromorphicJets.taylorCoefficient_cost (Real.exp_pos _) point j

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
open OAI.Analysis

open Real (exp log)
open MatrixApprox

open Line

variable [IsSurface S] {x : S} {z : ℂ}
variable {ι : Type} {P : ι → Port S} {s : Seed S ι} {i j : ι}
variable {t : Scope S} {f g h : S → ℂ} {L : Line S}
variable {p m n : ℕ}

lemma laur_edge (ι : Type) [DecidableEq ι] {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ p m n : ℕ, ∀ (i : ι) (w : ℂ), 1 ≤ ‖w‖ → ‖w‖ ≤ exp (ε/2) →
      MatSmall (ε*(m+n) + C*p) (laurJet p m n i w) := by
  obtain ⟨C,hc,h⟩ := JetWidths.taylorCoefficient_zpow (half_pos hε)
  refine ⟨_,hc, fun p m n i w hw hw' k j => ?_⟩
  simp only [laurJet,Matrix.of_apply]
  split
  · have np := lt_of_lt_of_le zero_lt_one hw
    have ht := Real.log_nonneg hw
    have e := Real.exp_log np
    refine (h _ ht (mode j) k.val w e.ge (fun _ => e.le)).trans (Real.exp_le_exp.mpr
      (add_le_add ?_ (mul_le_mul_of_nonneg_left (by exact_mod_cast k.isLt.le) hc.le)))
    have b : |(mode j : ℝ)| ≤ (m : ℝ) + n := by
      norm_cast
      cases j <;> simp only [mode,Sum.elim_inl,Sum.elim_inr, abs_le] <;> omega
    linear_combination ε * b + |(mode j : ℝ)| * ((Real.log_le_iff_le_exp np).mpr hw')
      + log ‖w‖ * (le_abs_self (mode j : ℝ))
  · rw [norm_zero]; positivity

def Seed.look (s : Seed S ι) (P : ι → Port S) (i : ι) : Scope S where
  frame := s.portFrame i
  height := coord (P i)

def Seed.peek (s : Seed S ι) (P : ι → Port S) (p n : ℕ) (i : ι) (x : S) :
    Matrix (Fin p) (ι × Fin n) ℂ :=
  .of fun k j => (s.look P i).C x k.val (s.sectionFn P j.1 j.2.val)

variable [Fintype ι] [DecidableEq ι] {w : ℂ}

def stick (i j : ι) (l : ℕ) (z : ℂ) : ℂ :=
  if j = i then z ^ (- (l:ℤ)-1) else 0

omit [Fintype ι] in
lemma stick_analytic (i j : ι) (l : ℕ) (hw : w ≠ 0) : AnalyticAt ℂ (stick i j l) w := by
  unfold stick; split
  · exact analyticAt_id.fun_zpow hw
  · exact analyticAt_const

omit [IsSurface S] in
lemma graph_peek (k : Fin p) (j : ι) (l : Fin n) :
    (laurJet p m n i w * s.graph P m n) k (j,l) =
      taylorCoefficient w k (stick i j l) + taylorCoefficient w k (taylorTruncation (s.tail P i j l) m) := by
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  simp only [Seed.graph, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
  congr 1
  · simp only [Matrix.one_apply,mul_ite,mul_zero,mul_one,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
      laurJet,dock,mode,Matrix.of_apply,Sum.elim_inl]
    unfold stick
    split_ifs with h
    · erw [ite_eq_left h]
      rfl
    · erw [ite_eq_right h]
      simp [taylorCoefficient_const]
  rw [Fintype.sum_prod_type,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · unfold taylorTruncation
    rw [taylorCoefficient_sum (f := fun d z => taylorCoefficient 0 d (s.tail P i j l) * z ^ d) (fun _ _ => analyticAt_const.mul (analyticAt_id.pow _)), ← Fin.sum_univ_eq_sum_range]
    simp only [laurJet,dock,mode,Matrix.of_apply,Sum.elim_inr,ite_true,zpow_natCast,taylorCoefficient_const_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm ..
  · intro i' _ hn
    simp [laurJet,dock,hn]

variable [CompactSpace S]

namespace Shade

variable (D : Shade s P)

omit [Fintype ι] [DecidableEq ι] in
lemma look (i : ι) (hw : ‖w‖ ≤ D.R) :
    Glass s.line (s.look P i) (place (P i) w) :=
  ⟨coordCoord ((deck (P i)).map_source (D.source i hw)), D.frame i hw⟩

lemma peek_err (i : ι) (hw : ‖w‖ < D.R) (hw' : 1 ≤ ‖w‖)
    (k : Fin p) (j : ι) (l : Fin n) :
    (s.peek P p n i (place (P i) w) - laurJet p m n i w * s.graph P m n) k (j,l) =
      taylorCoefficient w k (fun z => s.tail P i j l z - taylorTruncation (s.tail P i j l) m z) := by
  have hx := placeWet D.H.legal i hw' hw.le
  have g := D.look i hw.le
  let f := s.tail P i j l
  have ha := (D.tail i j l hw.le).1
  have hb := stick_analytic i j l (norm_pos_iff.mp (zero_lt_one.trans_le hw'))
  have he : s.peek P p n i (place (P i) w) k (j,l) = taylorCoefficient w k (fun z => f z + stick i j l z) := by
    refine (D.base.regular j l (wet_ne hx j)).cf_read g.focus g.frame (z := w)
      (F := fun z => f z + stick i j l z) ?_ _
    have hy := (deck (P i)).map_source (D.source i hw.le)
    have hzw : ‖coord (P i) (place (P i) w)‖ < D.R := by rw [coord_place (D.source i hw.le)]; exact hw
    filter_upwards [(coordCoord hy).1.continuousAt.norm (gt_mem_nhds hzw),
      (deck (P i)).open_target.eventually_mem hy] with y hz hy'
    change ‖coord (P i) y‖ < D.R at hz
    have : w + delta (s.look P i).height (place (P i) w) y = coord (P i) y := by
      simp [delta,Seed.look,coord_place (D.source i hw.le)]
    rw [this]
    unfold f
    rw [D.tail_eq _ _ _ hz.le, place_coord hy', stick,
      show -(l.val:ℤ)-1 = -(((l.val+1 : ℕ) : ℤ)) by omega,
      zpow_neg, zpow_natCast, one_div]
    simp only [show (j = i) = (i = j) from propext eq_comm, sub_add_cancel]
    rfl
  rw [Matrix.sub_apply,graph_peek,he,taylorCoefficient_sub ha (analyticAt_taylorTruncation ..)]
  unfold taylorCoefficient
  rw [taylorSeries_fun_add ha hb,map_add]
  abel

lemma rim_error :
    ∃ c > 0, ∀ p m n : ℕ, ∀ i w, 1 ≤ ‖w‖ → ‖w‖ ≤ exp (D.b/3) →
      MatSmall (-(D.b/2)*m + c*p)
        (s.peek P p n i (place (P i) w) - laurJet p m n i w * s.graph P m n) := by
  let r := exp (D.b/2) - exp (D.b/3)
  have b := D.pos
  have hr : 0 < r := sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  let F := D.C*D.C / (1 - exp (-(D.b/2)))
  have hF : 0 < F := div_pos (mul_pos D.cp D.cp)
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  let u := max 0 (-log r)
  have hu : 0 ≤ u := le_max_left ..
  refine ⟨F + u,add_pos_of_pos_of_nonneg hF hu, ?_⟩
  rintro p m n i w hw hw' k ⟨j,l⟩
  rw [D.peek_err i (hw'.trans_lt (Real.exp_lt_exp.mpr (by linarith))) hw]
  refine (taylorCoefficient_cost hr ?_ k.val (d := F + -(D.b/2)*m)).trans (Real.exp_le_exp.mpr ?_)
  · intro z hz
    have hz' : ‖z‖ ≤ exp (D.b/2) :=
      by rw [mem_closedBall, dist_eq_norm] at hz; unfold r at hz; linarith [norm_sub_norm_le z w]
    have hlo : exp (D.b/2) < D.R := Real.exp_lt_exp.mpr (by linarith)
    refine ⟨(D.tail _ _ _ (hz'.trans hlo.le)).1.sub (analyticAt_taylorTruncation ..),
      (norm_sub_taylorTruncation_le (D.tail_an _ _ _) (fun _ hz => (D.tail _ _ _
        (mem_closedBall_zero_iff.mp (sphere_subset_closedBall hz))).2) hz' hlo m).trans ?_⟩
    rw [show exp (D.b/2) / D.R = exp (-(D.b/2)) by rw [← Real.exp_sub]; ring_nf,
      ← Real.exp_nat_mul, mul_div_right_comm, Real.exp_add, mul_comm (m:ℝ)]
    exact mul_le_mul_of_nonneg_right (toExp F) (Real.exp_pos _).le
  have hk : (k.val:ℝ)+1 ≤ p := by exact_mod_cast k.isLt
  have hku : -log r ≤ u := le_max_right ..
  nlinarith only [hF,hu,hku,hk,Nat.cast_nonneg (α := ℝ) k.val]

omit [DecidableEq ι] in
lemma rift_lens (ht : t.Ready s P) :
    ∃ c > 0, ∀ p : ℕ, ∀ i w, 1 ≤ ‖w‖ → ‖w‖ ≤ D.R →
      MatSmall (c*p) (lens (s.look P i) t (place (P i) w) p) ∧
      MatSmall (c*p) (lens t (s.look P i) (place (P i) w) p) := by
  have H : ∀ᶠ c : ℝ in atTop, ∀ i x, x ∈ (puff P D.b i).disk ∩ wet P →
      ∀ p : ℕ, MatSmall (c*p) (lens (s.look P i) t x p) ∧ MatSmall (c*p) (lens t (s.look P i) x p) := by
    refine eventually_all.mpr fun i => ?_
    have hi := D.H.legal.sound i
    have hK := hi.compact.inter (leaky_wet D.base.legal).compact
    have h₁ : ∀ x ∈ (puff P D.b i).disk ∩ wet P, Glass s.line (s.look P i) x :=
      fun x hx => ⟨coordCoord (hi.disk_target hx.1), D.H.good.frame i _ hx.1⟩
    have h₂ : ∀ x ∈ (puff P D.b i).disk ∩ wet P, Glass s.line t x :=
      fun x hx => ht.glass hx.2
    filter_upwards [compact_lens hK h₂ h₁, compact_lens hK h₁ h₂]
      with c hc hc' x hx p using ⟨hc x hx p,hc' x hx p⟩
  obtain ⟨c,hc,h⟩ := ((eventually_gt_atTop 0).and H).exists
  exact ⟨c,hc, fun p i _ hw hu =>
    h i _ ⟨placeDisk _ hu,placeWet D.H.legal i hw hu⟩ p⟩

end Shade

omit [Fintype ι] [DecidableEq ι] in
lemma Sound.rift_eq (H : Sound s P) (ht : t.Ready s P)
    (hx : x ∈ wet P) (g : Glass s.line (s.look P i) x) (p n : ℕ) :
    s.peek P p n i x = lens (s.look P i) t x p * s.jets P t p n x ∧
    s.jets P t p n x = lens t (s.look P i) x p * s.peek P p n i x := by
  constructor <;>
    ext k ⟨j,l⟩ <;>
    simp only [Matrix.mul_apply,Seed.jets,Matrix.of_apply,← H.cf_jet ht hx]
  · exact (ht.glass hx).refract g (H.regular _ _ (wet_ne hx j)).safe k
  · exact g.refract (ht.glass hx) (H.regular _ _ (wet_ne hx j)).safe k

lemma Sound.rift_back (H : Sound s P) (ht : t.Ready s P) :
    ∃ a > 0, ∃ c > 0, ∃ b > 0, ∀ p m n : ℕ, ∀ i w, 1 ≤ ‖w‖ → ‖w‖ ≤ exp b →
      ∃ B : Matrix (Fin p) (Fin p) ℂ,
        MatSmall (-a*m + c*p)
          (laurJet p m n i w * s.graph P m n - B * s.jets P t p n (place (P i) w)) ∧
        MatSmall (c*p) B := by
  obtain ⟨D⟩ := H.shade
  obtain ⟨c,hc,h⟩ := D.rim_error
  obtain ⟨d,hd,g⟩ := D.rift_lens ht
  have bp := D.pos
  refine ⟨D.b/2, by positivity, c+d, by positivity, D.b/3, by positivity, fun p m n i w hw hu => ?_⟩
  have hlo : ‖w‖ ≤ D.R := hu.trans (Real.exp_le_exp.mpr (by linarith))
  refine ⟨_, ?_, (g p i w hw hlo).1.mono (by gcongr; linarith)⟩
  rw [← (H.rift_eq ht (placeWet D.H.legal i hw hlo) (D.look i hlo) p n).1, ← neg_sub]
  exact (h p m n i w hw hu).neg.mono (by gcongr; linarith)

lemma Sound.rift (H : Sound s P) (ht : t.Ready s P) :
    ∃ a > 0, ∀ ε > 0, ∃ c > 0, ∃ b > 0, ∀ p m n : ℕ, ∀ i w, 1 ≤ ‖w‖ → ‖w‖ ≤ exp b →
      ∃ B : Matrix (Fin p) (Raw ι m n) ℂ,
        MatSmall (-a*m + c*p) (s.jets P t p n (place (P i) w) - B * s.graph P m n) ∧
        MatSmall (ε*(m+n) + c*p) B ∧
        ∀ k j, dock j ≠ i → B k j = 0 := by
  obtain ⟨D⟩ := H.shade
  obtain ⟨c,hc,h⟩ := D.rim_error
  obtain ⟨d,hd,g⟩ := D.rift_lens ht
  have bp := D.pos
  refine ⟨D.b/2, by positivity, fun ε hε => ?_⟩
  obtain ⟨f,hf,j⟩ := laur_edge ι hε
  refine ⟨c+d+f+1, by positivity, min (D.b/3) (ε/2), by positivity, fun p m n i w hw hu => ?_⟩
  rw [Real.exp_monotone.map_min,le_min_iff] at hu
  have hlo : ‖w‖ ≤ D.R := hu.1.trans (Real.exp_le_exp.mpr (by linarith))
  have u := (g p i w hw hlo).2
  refine ⟨_ * laurJet p m n i w, ?_, (u.mul (j p m n i w hw hu.2)).mono ?_, ?_⟩
  · rw [(H.rift_eq ht (placeWet D.H.legal i hw hlo) (D.look i hlo) p n).2,
      Matrix.mul_assoc,← Matrix.mul_sub]
    apply (u.mul (h p m n i w hw hu.1)).mono
    rw [Fintype.card_fin]
    nlinarith only [hf,Nat.cast_nonneg (α := ℝ) p, Real.log_le_self (Nat.cast_nonneg p)]
  · rw [Fintype.card_fin]
    nlinarith only [hc,Nat.cast_nonneg (α := ℝ) p, Real.log_le_self (Nat.cast_nonneg p)]
  · intro k v hn
    simp [Matrix.mul_apply,laurJet,hn]

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
