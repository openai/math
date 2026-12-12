module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.PolynomialNorms
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Bounds
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.PolynomialRescaling
import OAI.NumberTheory.Transcendence.Curves.Taylor.RationalGrowth
import OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation.PolydiscPeaks
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Funext
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.RootGrid

/-!
# Disk norm conventions and specialization to the polydisk estimates

Cp: closed disk sup = open disk sup = Gauss max.
Uses the unit disk bounds and line trick from
`OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation.Gauss` and
`Curves.Taylor.RationalGrowth` for radius limits.
Arch: RootGrid as in OAI.NumberTheory.Transcendence.PeriodRelations.Specialization.PolyBounds (including adaptation).
Cf. also `OAI.NumberTheory.Transcendence.IteratedPeriods.Nash.Residual` for the funext argument.

This builds on the proof of the return bounds.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights

open Filter Metric MvPolynomial Real

variable {σ : Type}

section Both

variable {F : Type} [NontriviallyNormedField F] {a : σ → F} {r : σ → ℝ}

private lemma sub (P : MvPolynomial σ F) :
    readings P (room a r) ⊆ readings P (roomClosed a r) :=
  Set.image_mono fun _ hx i hi => ball_subset_closedBall (hx i hi)

private lemma hasPeak (hr : ∀ i, 0 < r i)
    (bdd : ∀ P, BddAbove (readings P (roomClosed a r)))
    (tight : ∀ P, upperBounds (readings P (room a r)) ⊆ upperBounds (readings P (roomClosed a r))) :
    PeakSpec a r := by
  have hne : (room a r).Nonempty := ⟨a, fun i _ => mem_ball_self (hr i)⟩
  have hc P : IsLUB (readings P (roomClosed a r)) (peak a r P) :=
    isLUB_csSup ((hne.image _).mono (sub P)) (bdd P)
  have ho P : IsLUB (readings P (room a r)) (peak a r P) :=
    ⟨fun _ h => (hc P).1 (sub P h), fun _ h => (hc P).2 (tight P h)⟩
  refine ⟨fun P hP => ?_, ho, hc⟩
  by_contra! h
  apply hP
  have hi i : (ball (a i) (r i)).Infinite := infinite_of_mem_nhds _ (ball_mem_nhds _ (hr i))
  apply MvPolynomial.funext_set _ hi
  intro x hx
  rw [map_zero, ← norm_le_zero_iff]
  exact ((ho P).1 ⟨x, hx, rfl⟩).trans h

end Both

private lemma arch (a : σ → ℂ) (r : σ → ℝ) (hr : ∀ i, 0 < r i) : PeakSpec a r := by
  apply hasPeak hr
  · intro P
    have hc : IsCompact (roomClosed a r) := isCompact_univ_pi fun _ => isCompact_closedBall _ _
    exact (hc.image (continuous_eval P).norm).bddAbove
  · have e : closure (room a r) = roomClosed a r := by
      rw [room, roomClosed, closure_pi_set]
      congr 1
      ext1 i
      exact closure_ball _ (hr i).ne'
    rintro P B h _ ⟨x, hx, rfl⟩
    rw [← e] at hx
    exact closure_minimal (fun y hy => h ⟨y, hy, rfl⟩)
      (isClosed_le (continuous_eval P).norm continuous_const) hx

section Cauchy

variable {F : Type} [NontriviallyNormedField F] {a : σ → F} {r : ℝ}
  {P : MvPolynomial σ F}

private lemma move (a : σ → F) (P : MvPolynomial σ F)
    {R : Type} [CommRing R] [Algebra F R] (x : σ → R) :
    aeval x (centered a P) = aeval (fun i => algebraMap F R (a i) + x i) P := by
  rw [centered, aeval_eq_bind₁, aeval_bind₁]
  simp only [map_add, aeval_C, aeval_X]

private lemma greatest_weighted (a : σ → F) (r : ℝ) (P : MvPolynomial σ F) :
    ∃ B, IsGreatest (Set.range (weighted a r P)) B := by
  have h : (Set.range (weighted a r P)).Finite := by
    refine (((centered a P).support.finite_toSet.image (weighted a r P)).insert 0).subset ?_
    rintro _ ⟨m, rfl⟩
    by_cases hm : (centered a P).coeff m = 0
    · exact Or.inl (by simp [weighted, hm])
    · exact Or.inr ⟨_, mem_support_iff.mpr hm, rfl⟩
  exact ⟨_, h.isCompact.isGreatest_sSup (Set.range_nonempty _)⟩

private def berkovichValues (P : MvPolynomial σ F) (a : σ → F) (r : ℝ) :=
  (fun v : MulRingSeminorm (MvPolynomial σ F) => v P) '' berkovichPolydisk a r

variable [Fintype σ]

private lemma berko_upper :
    upperBounds (Set.range (weighted a r P)) ⊆ upperBounds (berkovichValues P a r) := by
  rintro B h _ ⟨v, ⟨hv, hc, hx⟩, rfl⟩
  let Q := centered a P
  let x (i : σ) := X i - C (a i)
  have he : aeval x Q = P := by
    rw [move, show (fun i => algebraMap F _ (a i) + x i) = X by
      funext i
      exact add_sub_cancel _ _, aeval_X_left_apply]
  change v P ≤ B
  rw [← he, aeval_def, eval₂_eq']
  rcases Q.support.eq_empty_or_nonempty with hz | hne
  · rw [hz, Finset.sum_empty, map_zero]
    apply le_trans _ (h (Set.mem_range_self 0))
    simp [weighted]
  apply (hv.apply_sum_le_sup hne).trans
  refine Finset.sup'_le _ _ fun m _ => ?_
  apply le_trans _ (h (Set.mem_range_self m))
  rw [map_mul, map_prod]
  change v (C _) * _ ≤ ‖Q.coeff m‖ * r ^ m.degree
  rw [hc, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simp only [map_pow]
  exact Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (apply_nonneg v _) _)
    fun i _ => pow_le_pow_left₀ (apply_nonneg v _) (hx i) _

variable [IsUltrametricDist F]

omit [Fintype σ] in
private lemma berko_more :
    readings P (roomClosed a (fun _ => r)) ⊆ berkovichValues P a r := by
  rintro _ ⟨x, hx, rfl⟩
  let v : MulRingSeminorm (MvPolynomial σ F) :=
    { toFun Q := ‖eval x Q‖
      map_zero' := by simp
      map_one' := by simp
      map_mul' := by simp
      neg' := by simp
      add_le' := by intro _ _; rw [map_add]; apply norm_add_le }
  refine ⟨v, ⟨?_, fun c => ?_, fun i => ?_⟩, rfl⟩
  · intro Q R
    change ‖eval x _‖ ≤ _
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max _ _
  · change ‖eval x (C c)‖ = ‖c‖
    rw [eval_C]
  · change ‖eval x _‖ ≤ r
    rw [map_sub, eval_X, eval_C, ← dist_eq_norm]
    exact hx i trivial

variable [IsAlgClosed F]

omit [IsUltrametricDist F] in
private lemma cauchy_of_grid (hr : 0 < r)
    (grid : ∀ (p : MvPolynomial σ F) (m), ∃ x : σ → F, (∀ i, ‖x i‖ ≤ 1) ∧
      ‖p.coeff m‖ ≤ ‖aeval x p‖) :
    upperBounds (readings P (room a (fun _ => r))) ⊆ upperBounds (Set.range (weighted a r P)) := by
  rintro B h _ ⟨m, rfl⟩
  let Q := centered a P
  have hc : Continuous (fun t => weighted a t P m) :=
    continuous_const.mul (continuous_id'.pow _)
  apply le_of_tendsto_of_frequently (hc.tendsto r)
  refine (Curves.DiskEstimates.frequently_norm F hr).mono ?_
  rintro _ ⟨ht, htr, t, rfl⟩
  obtain ⟨x, hx, hx'⟩ := grid (puff t id Q) m
  change ‖Q.coeff m * t ^ m.degree‖ ≤ _ at hx'
  rw [norm_mul, norm_pow, aeval_puff (norm_pos_iff.mp ht), move] at hx'
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hx'
  refine hx'.trans (h ⟨_, fun i _ => ?_, rfl⟩)
  change dist (a i + t * x i) (a i) < r
  rw [dist_eq_norm, add_sub_cancel_left, norm_mul]
  exact (mul_le_of_le_one_right ht.le (hx i)).trans_lt htr

private lemma approaches (hr : 0 < r) :
    upperBounds (readings P (room a (fun _ => r))) ⊆ upperBounds (Set.range (weighted a r P)) := by
  refine cauchy_of_grid hr fun p m => ?_
  obtain ⟨x, hx, hx'⟩ := OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation.peak p
  exact ⟨x, hx, hx' m⟩

private lemma cp_peak (a : σ → F) (hr : 0 < r) : PeakSpec a (fun _ => r) := by
  apply hasPeak (fun _ => hr)
  · intro P
    obtain ⟨_, h⟩ := greatest_weighted a r P
    exact ⟨_, fun _ hx => berko_upper h.2 (berko_more hx)⟩
  · exact fun _ _ h _ hx => berko_upper (approaches hr h) (berko_more hx)

private lemma cp_gauss (a : σ → F) (hr : 0 < r) : GaussSpec a r := by
  let f := peak a (fun _ => r)
  let S := room a (fun _ => r)
  have lub P : IsLUB (readings P S) (f P) := (cp_peak a hr).lub_open P
  have le P {x} (hx : x ∈ S) : ‖eval x P‖ ≤ f P := (lub P).1 ⟨_, hx, rfl⟩
  have ha : a ∈ S := fun _ _ => mem_ball_self hr
  have nn P : 0 ≤ f P := (norm_nonneg _).trans (le P ha)
  constructor
  · intro P
    obtain ⟨B, h⟩ := greatest_weighted a r P
    have h₁ := approaches hr (lub P).1 h.1
    have h₂ := (lub P).2 fun _ hx => berko_upper h.2 (berko_more (sub _ hx))
    rwa [h₁.antisymm h₂] at h
  · intro P
    exact ⟨berko_upper (approaches hr (lub P).1),
      fun _ h => (lub P).2 fun _ hx => h (berko_more (sub _ hx))⟩
  · intro P Q
    apply (lub _).2
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (le P hx) (le Q hx))
  · intro c
    refine le_antisymm ((lub _).2 ?_) ?_
    · rintro _ ⟨x, _, rfl⟩
      simp
    · simpa using le (C c) ha
  · intro P Q
    apply le_antisymm
    · apply (lub _).2
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [map_mul, norm_mul]
      exact mul_le_mul (le P hx) (le Q hx) (norm_nonneg _) (nn _)
    · apply ((lub P).mul_right (nn Q)).2
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      apply ((lub Q).mul_left (norm_nonneg _)).2
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have same z : z ∈ S ↔ ∀ i, ‖z i - a i‖ < r := by
        simp [S, room, Set.mem_pi, dist_eq_norm]
      obtain ⟨z, hz, hm⟩ := OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation.merge P Q ((same x).mp hx) ((same y).mp hy)
      exact hm.trans (le _ ((same z).mpr hz))

end Cauchy

public theorem Disks.of_prerequisites : Disks where
  arch a r hr := Heights.arch a r hr
  cauchy a r hr P m := by
    refine cauchy_of_grid hr ?_ ((Heights.arch a _ (fun _ => hr)).lub_open P).1 (Set.mem_range_self m)
    intro p n
    obtain ⟨x, hx, hx'⟩ := p.exists_root_norm_ge_coeff n (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
    exact ⟨x, fun i => (hx i).norm_eq_one.le, hx'⟩
  padic _ _ a _ hr := ⟨cp_peak a hr, cp_gauss a hr⟩

section Specialization

variable [Fintype σ] {F : Type} [NormedField F] [CharZero F]
  {s : Stage} {a : σ → F}

omit [CharZero F] in
private lemma excludes {ξ K : ℝ}
    (disc : PeakSpec a (fun _ => exp (-(2 * K))))
    (h : BallBound a ξ K) :
    Excludes a ξ K := by
  rintro ⟨D, P, hD, hP, hd, hc, ht⟩
  obtain ⟨x, hx, hx'⟩ := h D hD P hP hd ((coeffBound_iff_log hP).mpr hc)
  have mem : x ∈ room a (fun _ => exp (-(2 * K))) :=
    fun i _ => (dist_le_pi_dist x a i).trans_lt hx
  let Q := MvPolynomial.map (algebraMap ℤ F) P
  have h' : exp (-(D * K ^ (1 - ξ))) < peak a (fun _ => exp (-(2 * K))) Q :=
    hx'.trans_le ((disc.lub_open Q).1 ⟨x, mem, congrArg norm (eval_map ..)⟩)
  exact (log_le_iff_le_exp ((exp_pos _).trans h')).mp ht |>.not_gt h'

private lemma equiv {ξ K : ℝ} (disc : PeakSpec a (fun _ => exp (-(2*K)))) :
    BallBound a ξ K ↔ Excludes a ξ K := by
  refine ⟨excludes disc, fun h D hD P hP hd hc => ?_⟩
  by_contra! tiny
  apply h
  refine ⟨D,P,hD,hP,hd,(coeffBound_iff_log hP).mp hc,?_⟩
  have ne := (MvPolynomial.map_injective (algebraMap ℤ F)
    (FaithfulSMul.algebraMap_injective ℤ F)).ne hP
  rw [map_zero] at ne
  rw [log_le_iff_le_exp (disc.pos _ ne)]
  apply (disc.lub_open _).2
  rintro _ ⟨x,hx,rfl⟩
  dsimp only
  rw [eval_map]
  exact tiny x (Metric.mem_ball.mpr ((dist_pi_lt_iff (exp_pos _)).mpr
    fun i => hx i (Set.mem_univ i)))

private lemma packages (dc : DichotomyAt s a)
    (disc : ∀ r : ℝ, 0 < r → PeakSpec a (fun _ => r)) (h : BallsAt F) (ha : Crisp s a) :
    ∃ ξ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ n in atTop, Excludes a ξ (s.k n) := by
  obtain ⟨κ, hκ, hep, -⟩ := dc.uniform ha
  obtain ⟨ξ, hξ, hb⟩ := h σ a κ hκ
  refine ⟨ξ, hξ, ?_⟩
  filter_upwards [hep, s.grows.eventually hb] with n hn hb
  exact excludes (disc _ (exp_pos _)) (hb hn)

end Specialization

public theorem Polydisk.of_prerequisites (b : Balls) (dc : Dichotomy)
    (d : Disks) : Polydisk where
  arch s a := packages (dc.arch s a) (fun _ h => d.arch a _ (fun _ => h)) b.1
  padic p _ s a ha := packages (dc.padic p s a) (fun _ h => (d.padic p a _ h).1)
    (b.2 p) ((dc.padic p s a).iff_avoids.mpr ha)
  equiv_arch := fun a _ _ => equiv (d.arch a _ (fun _ => exp_pos _))
  equiv_padic p _ := fun a _ _ => equiv (d.padic p a _ (exp_pos _)).1

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights
