module

public import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Disk
public import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Calibration
public import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.FiniteCover
public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Markings

/-!
# Paths for uniform elliptic calibration

Construct marked pairs in the compact region and paths that turn the
estimates for pairs into a bound on displacement around a loop.
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn
open Presentation Circuit CAT Leakage Equiv Filter Return
open UpperHalfPlane
open scoped MatrixGroups Topology
open Real (exp)

lemma endpoints_ne : regionI ≠ regionTranslate := by
  intro h
  have g := congrArg (fun x : CompactRegion => (x.val : ℂ)) h
  simp [regionI, regionTranslate, coe_M_smul] at g

/-- Finite chains of short Euclidean steps in the compact region. -/
structure Steps (r : ℝ) (a b : CompactRegion) where
  n : ℕ
  v : ℕ → CompactRegion
  start : v 0 = a
  stop : v n = b
  short (i : ℕ) (hi : i < n) : dist ((v (i + 1)).val : ℂ) (v i).val < r

lemma steps {r : ℝ} (hr : 0 < r) (a b : CompactRegion) : Nonempty (Steps r a b) := by
  let K := Metric.closedBall (0 : ℂ) 4 ∩ {z : ℂ | 3 / 4 ≤ z.im}
  have inner (x : CompactRegion) : (x.val : ℂ) ∈ K :=
    ⟨mem_closedBall_zero_iff.mpr x.2.1, x.2.2⟩
  have cv : Convex ℝ K :=
    (convex_closedBall _ _).inter (convex_halfSpace_ge Complex.imLm.isLinear _)
  obtain ⟨γ, inside⟩ := (cv.isPathConnected ⟨_, inner a⟩).joinedIn _ (inner a) _ (inner b)
  obtain ⟨t, h0, ht, ⟨n, hn⟩, short⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun (z : ℂ) => (Metric.isOpen_ball (x := z) (ε := r / 2)).preimage γ.continuous)
      (fun s _ => Set.mem_iUnion.mpr ⟨γ s, Metric.mem_ball_self (half_pos hr)⟩)
  let v (i : ℕ) : CompactRegion :=
    ⟨⟨γ (t i), lt_of_lt_of_le (by norm_num) (inside _).2⟩,
      mem_closedBall_zero_iff.mp (inside _).1, (inside _).2⟩
  refine ⟨n, v, Subtype.ext (UpperHalfPlane.ext ?_), Subtype.ext (UpperHalfPlane.ext ?_),
    fun i _ => ?_⟩
  · change γ (t 0) = _
    rw [h0, γ.source]
  · change γ (t n) = _
    rw [hn n le_rfl, γ.target]
  obtain ⟨z, hz⟩ := short i
  exact (dist_triangle_right _ _ z).trans_lt <| (add_lt_add
    (hz (Set.right_mem_Icc.mpr (ht i.le_succ)))
    (hz (Set.left_mem_Icc.mpr (ht i.le_succ)))).trans_eq (add_halves r)

lemma Lambda.mem {l : ℍ → ℂ} (h : Lambda l) (a : ℍ) : l a ∈ Meromorphic.Base rail :=
  (mem_base_rail _).mpr ⟨h.ne_zero a, h.ne_one a⟩

lemma Lambda.cover {l : ℍ → ℂ} (h : Lambda l) :
    IsQuotientCoveringMap (fun a : ℍ => (⟨l a, h.mem a⟩ : Meromorphic.Base rail)) Deck :=
  h.qcov _ mem_base_rail

/-- Geometry, fixed before temperature, site counts, mode counts, etc. -/
structure Shape where
  l : ℍ → ℂ
  lam : Lambda l
  S : Set SL(2, ℤ)
  finite : S.Finite
  one_mem : 1 ∈ S
  trip : ∀ δ > 0, ∃ L ≥ 1, ∀ H ≥ L, ∀ Y ≥ L * H, HasReturnDisks l S H Y δ
  h : ℝ
  high : 4 ≤ h
  core (a : CompactRegion) : Meromorphic.Core rail h (l a)
  r : ℝ
  r_pos : 0 < r
  near (a : CompactRegion) (b : ℍ) (g : dist (b : ℂ) a.val < r) :
    Near lam.cover a b ∧ dist (l b) (l a) < exp (-1000 * h)
  there : Steps r regionI regionTranslate
  back  : Steps r regionTranslate regionI

lemma shape (ex : ExistsLambda) (tr : ReturnDisksAtScale) : Nonempty Shape := by
  obtain ⟨l, lam⟩ := ex
  obtain ⟨S, fin, one, trip⟩ := tr l lam
  obtain ⟨h, high, core⟩ :=
    ((eventually_ge_atTop 4).and (into_core (isCompact_region.image lam.continuous)
      (Set.image_subset_iff.mpr (fun x _ => lam.mem x)))).exists
  obtain ⟨r, hr, near⟩ := near_uniform lam.cover isEmbedding_coe.isInducing
    isCompact_region (Real.exp_pos (-1000 * h))
  exact ⟨l, lam, S, fin, one, trip, h, high, fun a => core _ ⟨a, a.2, rfl⟩,
    r, hr, fun a => near a a.2, (steps hr _ _).some, (steps hr _ _).some⟩

namespace Shape

/-- With η fixed, one can choose the short-call tolerance. With its strike t fixed,
choose second tolerance. With second strike and state radius fixed get return tolerance. -/
structure Rate (η t T B y ζ ε : ℝ) : Prop where
  short : y = η / 2
  eps_pos : 0 < ε
  quotas : ErrorBudget η t T (4 * B) (2 * ζ) (2 * ε) (2 * ε)

variable (s : Shape)

structure Geom (H Y δ : ℝ) : Prop where
  height : s.h ≤ H
  radius : exp (-H) < s.r
  trips : HasReturnDisks s.l s.S H Y δ

lemma geom_freq : ∀ δ > 0, ∃ L ≥ 1, ∀ H ≥ L, ∀ Y ≥ L * H, s.Geom H Y δ := by
  intro δ hd
  obtain ⟨L, hL, tr⟩ := s.trip δ hd
  obtain ⟨M, g⟩ := eventually_atTop.mp
    (((eventually_ge_atTop L).and (eventually_ge_atTop s.h)).and
      (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds s.r_pos)))
  obtain ⟨⟨hM, -⟩, -⟩ := g M le_rfl
  refine ⟨M, hL.trans hM, fun H hH Y hY => ?_⟩
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := g H hH
  exact ⟨h₂, h₃, tr H h₁ Y ((mul_le_mul_of_nonneg_right hM (by linarith)).trans hY)⟩

def rules : Rules where
  S := s.S
  finite := s.finite
  one_mem := s.one_mem
  geom := s.Geom
  geom_freq := s.geom_freq
  returns g := g.trips.nonempty
  C := max (4 ^ s.there.n) (4 ^ s.back.n) * 10 ^ 6
  C_pos := by positivity
  rate := Rate
  rate_exists := by
    intro η hη
    refine ⟨η / 2, half_pos hη, fun t ht => ?_⟩
    obtain ⟨ζ, hζ, g⟩ := exists_errorBudget hη ht
    refine ⟨ζ / 2, half_pos hζ, fun T hT B hB => ?_⟩
    obtain ⟨τ, hτ, q⟩ := g T hT (4 * B) (by positivity)
    exact ⟨τ / 2, half_pos hτ, rfl, half_pos hτ, by simpa only [two_mul, add_halves]⟩

end Shape

variable {ι : Type} {w : ThermalScale ι}
variable {X : Type} [Alphabet X] {A : StateSpace} [A.Buffered]

/-- A marking for replicated registers, over the modular parameter. -/
structure CalibrationData (s : Shape) (P : Pattern w) (ρ : Deck →* Perm X) where
  cover : Curves.Cover rail
  deg_pos : 0 < cover.deg
  pt : ℍ → EndpointFamily cover (P.block X)
  z (a : ℍ) (i : ι) : (pt a i).z = s.l a
  mark (a : ℍ) (i : ι) : Set.range (pt a i).mark ⊆ Set.range (P.rep X ρ i)
  move {a b : ℍ} (g : Near s.lam.cover a b) (i : ι) : pt b i = (pt a i).move (s.l b)
  equivariant (g : Deck) (a : ℍ) (i : ι) :
    pt (g • a) i = (pt a i).shift (P.embedEquiv (ρ g) i)

open scoped Alphabet in
lemma rigging [Curves.Cover.RET] (s : Shape) (P : Pattern w) (ρ : Deck →* Perm X) :
    Nonempty (CalibrationData s P ρ) := by
  obtain ⟨b⟩ := exists_markedCover s.lam.cover ρ.rangeRestrict
  refine ⟨b.cover, b.deg_pos, fun a i => b.pt (P.rep X ρ.range.subtype i) a,
    fun _ _ => rfl, ?_, fun g i => b.move _ g, fun g a i => b.equivariant _ g a⟩
  intro a i
  rw [b.mark]
  rintro _ ⟨⟨_, d, rfl⟩, rfl⟩
  exact ⟨d, rfl⟩

variable {s : Shape} {P : Pattern w} {ρ : Deck →* Perm X}
variable {H Y δ η t T B y ζ ε : ℝ} {f : CompactRegion → A X}

namespace TileReturn

variable {S : Set SL(2, ℤ)} {a b : CompactRegion} {p : BoundaryRotation Deck} (r : TileReturn S H Y δ a b p)

def mask (P : Pattern w) (ρ : Deck →* Perm X) : Mask (P.block X) where
  good := {z | r.q z < 1 / 2}
  perm z := P.embedEquiv (ρ (p.g z))
  locally_eq z hz := by
    have ha := (r.good z hz).1
    filter_upwards [r.q.continuous.continuousAt.eventually (gt_mem_nhds hz),
      p.locally z (ha ▸ one_ne_zero)] with z' g g'
    exact ⟨g, by rw [g']⟩
  finite :=
    (p.finite.image (fun g => P.embedEquiv (ρ g))).subset
      (Set.image_subset_iff.mpr (fun z _ => ⟨_, ⟨z, rfl⟩, rfl⟩))

open MeasureTheory

lemma mask_failure : circleMeasure.real (r.mask P ρ).goodᶜ ≤ 2 * δ := by
  rw [show (r.mask P ρ).goodᶜ = {z | 1 / 2 ≤ r.q z} from Set.ext fun z =>
    (not_lt : ¬ r.q z < 1 / 2 ↔ _)]
  have h := (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall r.nonneg)
    (r.q.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (1 / 2)).trans r.mean
  linarith

end TileReturn

lemma Prepared.rules_rate
    (pf : Prepared s.rules P.k H Y δ η t T B y ζ ε ρ f) :
    Shape.Rate η t T B y ζ ε :=
  pf.rate

lemma TileReturn.test {a b : CompactRegion} {p : BoundaryRotation Deck} (r : TileReturn s.S H Y δ a b p)
    (pf : Prepared s.rules P.k H Y δ η t T B y ζ ε ρ f)
    {c : CompactRegion} {d : Bool} (g : (if d then f c else f a) = f b) :
    MarkedPair.test P (f a) (f c) (2 * B) ε (2 * ε) d (r.mask P ρ) := by
  refine ⟨fun z => ρ (p.g z), fun _ _ => rfl, r.mask_failure.trans ?_,
    p.boundary (fun u => run (ρ u)) (f a), ?_, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left pf.small.le (by norm_num)
  · rw [g]
    exact (pf.move _ _ _ r).le
  · intro z
    rw [BoundaryRotation.boundary_apply, dist_chord_left, mul_assoc, two_mul]
    refine (mul_le_of_le_one_left dist_nonneg (p.a z).property.2).trans
      ((dist_triangle_right _ _ (A.anchor X 1)).trans
        (add_le_add (pf.bounded a).le ?_))
    rw [← A.run_anchor (ρ (p.g z)), dist_run]
    exact (pf.bounded a).le
  · intro z hz
    dsimp only
    rw [BoundaryRotation.boundary_apply, (r.good z hz).1, chord_one, dist_self]
    exact mul_nonneg pf.rules_rate.eps_pos.le (Real.sqrt_nonneg _)

namespace CalibrationData

variable (R : CalibrationData s P ρ)

/-- The marking is locally flat throughout the return disk. At its center the marking
lies over b and at good boundary points it lies over a up to rotation. -/
lemma voyage {a b : CompactRegion} {p : BoundaryRotation Deck} (g : s.Geom H Y δ)
    (r : ReturnDisk s.l s.S H Y δ a b p) {z : ℂ} (hz : s.l (r.τ 0) = z) :
    MarkedDisk H (s.l a) (R.pt a) (R.pt b) z (r.toTileReturn.mask P ρ) (s.l ∘ r.τ) where
  analytic := r.analytic
  start := hz
  base _ _ := s.lam.mem _
  away w hw := by rw [dist_eq_norm]; exact r.avoids w hw
  close w hw := by rw [dist_eq_norm]; exact r.near w hw
  lifted := by
    refine .of_forall fun i => ⟨fun w => R.pt (r.τ w) i, fun _ _ => R.z _ _,
      ?_, R.move ((s.near b (r.τ 0) (by
        rw [dist_eq_norm]; exact r.center.trans_lt g.radius)).1) _, ?_⟩
    · intro w hw
      have ct : ContinuousAt r.τ w :=
        isEmbedding_coe.isInducing.continuousAt_iff.mpr (r.hol w hw).continuousAt
      filter_upwards [ct.eventually (near_eventually s.lam.cover _)] with w' h
      exact R.move h _
    · intro w hw
      let a' : ℍ := (p.g w)⁻¹ • r.τ w
      have ha : Near s.lam.cover a a' :=
        (s.near a a' (by rw [dist_eq_norm]; exact (r.good w hw).2.trans_lt g.radius)).1
      have ha' : p.g w • a' = r.τ w := smul_inv_smul _ _
      dsimp only [Function.comp_apply]
      rw [← ha', R.equivariant, R.move ha, s.lam.invar (p.g w) a']
      rfl

lemma nearMarking (H : ℝ) (a : ℍ) : NearMarking H (s.l a) (R.pt a) :=
  .of_forall fun i => by rw [R.z, dist_self]; positivity

lemma mark_liftPerm (a : ℍ) (i : ι) :
    Set.range (R.pt a i).mark ⊆ Set.range (P.liftPerm X i) :=
  (R.mark a i).trans (by rintro _ ⟨g, rfl⟩; exact ⟨ρ g, rfl⟩)

/-- MarkedPair per pair; no small-step requirement here. -/
lemma markedPair (g : s.Geom H Y δ)
    (pf : Prepared s.rules P.k H Y δ η t T B y ζ ε ρ f)
    (a b : CompactRegion) :
    MarkedPair P H (s.l a) (s.l b) (R.pt a) (R.pt b) (f a) (f b) (2 * B) ε (2 * ε) where
  height := s.high.trans g.height
  coreX := (s.core a).mono g.height
  coreY := (s.core b).mono g.height
  nearX := R.nearMarking _ _
  nearY := R.nearMarking _ _
  start := .of_forall (R.mark_liftPerm _)
  stop  := .of_forall (R.mark_liftPerm _)
  fromX z hz hd := by
    rw [dist_eq_norm] at hz hd
    obtain ⟨p, r, hr⟩ := g.trips.trip a a z hz hd
    exact ⟨_, _, r.toTileReturn.test pf rfl, R.voyage g r hr⟩
  fromY z hz hd := by
    rw [dist_eq_norm] at hz hd
    obtain ⟨p, r, hr⟩ := g.trips.trip a b z hz hd
    exact ⟨_, _, r.toTileReturn.test pf rfl, R.voyage g r hr⟩

end CalibrationData

end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn
