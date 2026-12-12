module

public import OAI.NumberTheory.Transcendence.Curves.Localization.CarrierSpec
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Module.Convex

/-!
# A polynomial-size alphabet of loops

Proves `CarrierClaim`. Each point is assigned a marker on a finite
mesh, in a controlled fashion: points in the core have nearby markers;
tiny edges (even outside the core) become edges between markers, with
a commuting transport square. Each general edge is a product of
32 tiny ones.

To construct the markers we project radially onto a circle when very
far out or very close to a puncture. This leaves every point deep in
the core, from which we discretize. Tiny edges near ends hence have
nearby projections and are sent to edges.

## Preliminaries on grids and refinement

Metric estimates for `GridPoint`; `Short.refine`, refining polygons
on specified mesh.
-/

noncomputable section

open Set Path.Homotopic.Quotient

namespace OAI.NumberTheory.Transcendence.Curves.Kernel

variable {A : Finset ℂ}
variable {x y z : U A} {p : πpath x y}
variable {n m : ℕ} {R : ℝ}

public section

/-! ## Grid -/

namespace GridPoint

variable {D H : ℕ}

/-- Round to a grid point. -/
lemma exists_near (z : ℂ) (hD : 0 < D) (hH : ‖z‖ * D + 1 ≤ (H : ℝ)) :
    ∃ w, GridPoint D H w ∧ dist z w ≤ 1 / D := by
  let t := z * D
  have ht : ‖t‖ + 1 ≤ (H : ℝ) := by simpa [t] using hH
  have hr (a : ℝ) (ha : |a| ≤ ‖t‖) : |round a| ≤ (H : ℤ) := by
    have h := abs_sub_abs_le_abs_sub (round a : ℝ) a
    rw [abs_sub_comm (round a : ℝ)] at h
    have : |(round a : ℝ)| ≤ (H : ℝ) := by linarith [abs_sub_round a]
    exact_mod_cast this
  let w : ℂ := ↑(round t.re) + ↑(round t.im) * Complex.I
  refine ⟨w / D, ⟨_, _, hr _ (Complex.abs_re_le_norm t),
    hr _ (Complex.abs_im_le_norm t), rfl⟩, ?_⟩
  have hne : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have he : z - w / D = (t - w) / D := by rw [sub_div, mul_div_cancel_right₀ z hne]
  rw [dist_eq_norm, he, norm_div, Complex.norm_natCast]
  gcongr
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h := add_le_add (abs_sub_round t.re) (abs_sub_round t.im)
  rw [add_halves] at h
  simpa [w] using h

/-- Finite set of grid points. -/
def points (D H : ℕ) : Finset ℂ :=
  let s := Finset.Icc (-(H : ℤ)) (H : ℤ)
  (s ×ˢ s).image fun p => (↑p.1 + ↑p.2 * Complex.I) / ↑D

@[simp] lemma mem_points (z : ℂ) : z ∈ points D H ↔ GridPoint D H z := by
  simp only [points, Finset.mem_image, Prod.exists, Finset.mem_product,
    Finset.mem_Icc, ← abs_le, GridPoint, and_assoc]
  simp_rw [eq_comm (b := z)]

lemma card_points (D H : ℕ) :
    (points D H).card ≤ (2 * H + 1) ^ 2 := by
  have h : (Finset.Icc (-(H : ℤ)) (H : ℤ)).card = 2 * H + 1 := by
    have h := Int.card_Icc_of_le (-(H : ℤ)) (H : ℤ) (by omega)
    omega
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, h, pow_two]

end GridPoint

/-! ## Refinement -/

variable {V : U A → Prop} {E : U A → U A → Prop}

/-- Subdivide along a segment with link conditions. -/
lemma Link.subdivide (hn : 0 < n) (hd : segment ℝ (x : ℂ) y ⊆ U A)
    (hv : ∀ u : U A, (u : ℂ) ∈ segment ℝ (x : ℂ) y → V u)
    (he : ∀ u v : U A, (u : ℂ) ∈ segment ℝ (x : ℂ) y →
      (v : ℂ) ∈ segment ℝ (x : ℂ) y → dist u v ≤ dist x y / n → E u v) :
    Link V E n (direct x y) := by
  let γ := segPathRep x y hd
  have hγ (a) : (γ a : ℂ) ∈ segment ℝ (x : ℂ) y := segPathRep_mem ..
  have h : Link V E n (direct x (γ 1)) := by
    refine iterate_unit (fun k t => Link V E k (direct x (γ t))) hn ?_ ?_
    · rw [γ.source, direct_refl]
      exact Link.refl
    · intro k _ a b _ hab hk
      have h : dist (γ a) (γ b) ≤ dist x y / n := by
        rw [Subtype.dist_eq, segPathRep_apply, segPathRep_apply, Path.segment_apply,
          Path.segment_apply, dist_lineMap_lineMap]
        change dist a b * dist x y ≤ dist x y / n
        exact (mul_le_mul_of_nonneg_right hab dist_nonneg).trans_eq (by ring)
      rw [← direct_trans (convex_segment ..) hd (left_mem_segment ..) (hγ a) (hγ b)]
      exact hk.step (fun _ => hv _ (hγ a)) (he _ _ (hγ a) (hγ b) h)
  rwa [γ.target] at h

/-- Snap all vertices simultaneously (leaving caps to the original
endpoints). -/
lemma Link.snap (hp : Link V E n p) (hx : V x) (hy : V y)
    {W : U A → Prop} {F : U A → U A → Prop} (f : U A → U A)
    (hv : ∀ x, V x → W (f x))
    (he : ∀ x y, E x y →
      F (f x) (f y) ∧ (direct x y).trans (direct y (f y)) =
        (direct x (f x)).trans (direct (f x) (f y)))
    (hx' : F x (f x)) (hy' : F (f y) y) :
    Link W F (n + 2) p := by
  have h : Link W F (n + 1) (p.trans (direct y (f y))) := by
    clear hy hy'
    induction hp with
    | refl => rw [refl_trans]; exact .one hx'
    | @step n y z p hp hy e ih =>
      obtain ⟨h, heq⟩ := he _ _ e
      have hy : V y := by
        cases hp with
        | refl => exact hx
        | step => exact hy (Nat.zero_lt_succ _)
      rw [trans_assoc, heq, ← trans_assoc]
      exact ih.step (fun _ => hv _ hy) h
  have h' := h.step (fun _ => hv _ hy) hy'
  rwa [trans_assoc, ← direct_symm y (f y), trans_symm, trans_refl] at h'

variable {ε : ℝ}

private def narrow (A : Finset ℂ) (R ε : ℝ) (x y : U A) : Prop :=
  InCore (2 * R) x ∧ InCore (2 * R) y ∧ dist x y ≤ ε / 50

private lemma Short.narrowLink (hp : Short R n p) (hR : 0 < R) (hε : 0 < ε) :
    Link (InCore (2 * R)) (narrow A R ε) (n * ⌈100 * R / ε⌉₊) p := by
  let m := ⌈100 * R / ε⌉₊
  have hm : 0 < m := by unfold m; positivity
  have hm' : 100 * R ≤ ε * (m : ℝ) := (div_le_iff₀' hε).mp (Nat.le_ceil _)
  induction hp with
  | refl => rw [zero_mul]; exact .refl
  | @step n y z _ _ e ih =>
    rw [Nat.succ_mul]
    have hd : dist y z ≤ 2 * R := by
      rw [Subtype.dist_eq, dist_eq_norm]
      exact (norm_sub_le ..).trans (by linarith [e.source.norm_le, e.target.norm_le])
    have hd' : dist y z / m ≤ ε / 50 := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hm)]
      linarith
    refine ih.trans (Link.subdivide hm e.segment_subset (fun _ => e.segment_core) ?_)
      (e.segment_core (left_mem_segment ..))
    exact fun _ _ hu hv huv => ⟨e.segment_core hu, e.segment_core hv, huv.trans hd'⟩

/-- Refinement with interior vertices in any sufficiently fine net. -/
lemma Short.refine_net (hp : Short R n p) (hR : 1 ≤ R)
    (hε : 0 < ε) (hεR : ε ≤ 1 / R)
    (h : ∀ x : U A, InCore (2 * R) x → ∃ y, V y ∧ dist x y ≤ ε / 100) :
    Link V (fun x y => Edge (4 * R) x y ∧ dist x y ≤ ε) (n * ⌈100 * R / ε⌉₊ + 2) p := by
  choose! f hf hfd using h
  have hr : 0 < R := by linarith
  have he (u) (hu : InCore (2 * R) u) : Edge (4 * R) u (f u) := by
    rw [show 4 * R = 2 * (2 * R) by ring]
    apply Edge.of_close hu (by linarith)
    rw [mul_comm 2 R, ← div_div]
    linarith [hfd u hu]
  have hx := hp.source.mono hr (show R ≤ 2 * R by linarith)
  have hy := hp.target.mono hr (show R ≤ 2 * R by linarith)
  refine (hp.narrowLink hr hε).snap hx hy f hf ?_ ⟨he _ hx, by linarith [hfd x hx]⟩
    ⟨(he _ hy).symm, by rw [dist_comm]; linarith [hfd y hy]⟩
  rintro u v ⟨hu, hv, hd⟩
  have hd' : dist (f u) (f v) ≤ ε / 25 := by
    linarith [dist_triangle (f u) u (f v), dist_triangle u v (f v),
      hfd u hu, hfd v hv, dist_comm u (f u)]
  have e : Edge (2 * R) u v := .of_dist hu hv (by
    rw [mul_comm 2 R, ← div_div]; linarith)
  have e' : Edge (4 * R) (f u) (f v) :=
    .of_dist (he _ hu).target (he _ hv).target (by
      rw [mul_comm 4 R, ← div_div]; linarith)
  exact ⟨⟨e', by linarith⟩,
    (e.direct_trans (he _ hv)).trans ((he _ hu).direct_trans e').symm⟩

/-- Polygon with small steps, grid vertices (except endpoints),
and controlled length. See also `Link.polygon`. -/
lemma Short.refine (hp : Short R n p) (hR : 1 ≤ R)
    (hε : 0 < ε) (hεR : ε ≤ 1 / R) :
    Link (fun x => GridPoint ⌈100 / ε⌉₊ ⌈500 * R / ε⌉₊ x)
      (fun x y => Edge (4 * R) x y ∧ dist x y ≤ ε) (n * ⌈100 * R / ε⌉₊ + 2) p := by
  refine hp.refine_net hR hε hεR ?_
  intro z hz
  let D := ⌈100 / ε⌉₊
  have hD : 0 < D := by unfold D; positivity
  have hε' : ε ≤ 1 := hεR.trans (one_div_le_one_div_of_le one_pos hR |>.trans (by norm_num))
  have hlo : 100 ≤ ε * D := (div_le_iff₀' hε).mp (Nat.le_ceil _)
  have hhi : (D : ℝ) ≤ 200 / ε := calc
    _ ≤ 100 / ε + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ _ := by rw [le_div_iff₀ hε, add_mul, div_mul_cancel₀ _ hε.ne']; linarith
  have hz' : ‖(z : ℂ)‖ * D + 1 ≤ 500 * R / ε := calc
    _ ≤ 2 * R * (200 / ε) + 1 := by gcongr; exact hz.norm_le
    _ ≤ _ := by
      rw [← mul_div_assoc, le_div_iff₀ hε, add_mul, div_mul_cancel₀ _ hε.ne']
      linarith
  obtain ⟨w, hw, hd⟩ := GridPoint.exists_near z hD (hz'.trans (Nat.le_ceil _))
  have hd' : dist (z : ℂ) w ≤ ε / 100 :=
    hd.trans ((div_le_iff₀ (Nat.cast_pos.mpr hD)).mpr (by linarith))
  have hw' : w ∈ U A := by
    apply hz.ball_subset
    rw [Metric.mem_ball', mul_comm 2 R, ← div_div]
    linarith
  exact ⟨⟨w, hw'⟩, hw, hd'⟩

end

namespace CarrierProof

/-! ## Radial projection -/

open AffineMap

private def rad (s : ℝ) (a z : ℂ) : ℂ :=
  lineMap a z (s / dist z a)

variable {s : ℝ} {a u v : ℂ}

private lemma rad_dist (hs : 0 ≤ s) (hu : 0 < dist u a) :
    dist (rad s a u) a = s := by
  rw [rad, dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    dist_comm a, div_mul_cancel₀ _ hu.ne']

private lemma abs_mul_of_nonneg_right (b : ℝ) (hs : 0 ≤ s) :
    |b * s| = |b| * s := by rw [abs_mul, abs_of_nonneg hs]

private lemma rad_move (s) (hu : 0 < dist u a) :
    dist u (rad s a u) = |dist u a - s| := by
  rw [rad, dist_right_lineMap, Real.norm_eq_abs, dist_comm a,
    ← abs_mul_of_nonneg_right _ hu.le, sub_mul, one_mul, div_mul_cancel₀ _ hu.ne']

/-- Nearby points project to nearby points. -/
private lemma rad_pair (hs : 0 ≤ s) (hu : 0 < dist u a)
    (h : dist u v ≤ dist u a / 20) :
    dist (rad s a u) (rad s a v) ≤ s / 10 := by
  have hv : 0 < dist v a := by linarith [dist_triangle u v a]
  let t := s / dist u a
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t * dist u a = s := div_mul_cancel₀ _ hu.ne'
  have huv : t * dist u v ≤ s / 20 := by
    simpa only [← mul_div_assoc, ht'] using mul_le_mul_of_nonneg_left h ht
  have h₁ : dist (lineMap a u t) (lineMap a v t) = t * dist u v := by
    rw [lineMap_apply_module, lineMap_apply_module, dist_add_left,
      dist_smul₀, Real.norm_eq_abs, abs_of_nonneg ht]
  have h₂ : dist (lineMap a v t) (rad s a v) = t * |dist v a - dist u a| := by
    rw [rad, dist_lineMap_lineMap, Real.dist_eq, dist_comm a,
      ← abs_mul_of_nonneg_right _ hv.le, sub_mul, div_mul_cancel₀ _ hv.ne',
      ← ht', ← mul_sub, abs_mul, abs_of_nonneg ht]
  refine (dist_triangle _ (lineMap a v t) _).trans ?_
  rw [show rad s a u = lineMap a u t from rfl, h₁, h₂, abs_sub_comm]
  linarith [mul_le_mul_of_nonneg_left (abs_dist_sub_le u v a) ht]

/-! ## Clipping -/

-- Abbreviations for metric calculations with coercions
private lemma tr (u v w : ℂ) : dist u w ≤ dist u v + dist v w := dist_triangle u v w
private lemma tl (u v w : ℂ) : dist u w ≤ dist v u + dist v w := dist_triangle_left u w v
private lemma tt (u v w : ℂ) : dist u w ≤ dist u v + dist w v := dist_triangle_right u w v
private lemma gap (u v : ℂ) : ‖u‖ ≤ dist u v + ‖v‖ := by simpa using tr u v 0
private lemma gap' (u v : ℂ) : ‖v‖ ≤ dist u v + ‖u‖ := by rw [dist_comm]; exact gap v u

-- Clipping radii: slightly larger than 1/R and slightly smaller than R
local notation "small(" t ")" => (1 / t * 21 / 20)
local notation "big(" t ")" => (t * 19 / 20)

private structure Clip (R : ℝ) (x : U A) (u : ℂ) : Prop where
  norm : ‖u‖ ≤ big(R)
  dist_ge (a : ℂ) : a ∈ A → small(R) ≤ dist u a
  hole (a : ℂ) : a ∈ A → dist (x : ℂ) a ≤ small(R) →
    u = rad small(R) a x
  far : big(R) ≤ ‖(x : ℂ)‖ → u = rad big(R) 0 x
  close : InCore R x → ∀ a ∈ A, dist (x : ℂ) u ≤ dist (x : ℂ) a / 10

private lemma exists_clip (g : Geometry A R) (x : U A) :
    ∃ u, Clip R x u := by
  have hr := g.large
  have hi := one_div_pos.mpr g.pos
  have hi' := one_div_le_one_div_of_le one_pos g.one_le
  by_cases hf : big(R) ≤ ‖(x : ℂ)‖
  · have h0 : 0 < dist (x : ℂ) 0 := by rw [dist_zero_right]; linarith
    let u := rad big(R) 0 x
    have hu : ‖u‖ = big(R) := by rw [← dist_zero_right]; exact rad_dist (by linarith) h0
    refine ⟨u, hu.le, ?_, ?_, fun _ => rfl, ?_⟩
    · intro a ha
      linarith [gap u a, g.norm_le ha]
    · intro a ha hd
      exfalso
      linarith [gap x a, g.norm_le ha]
    · intro hx a ha
      unfold u
      rw [rad_move _ h0, dist_zero_right, abs_of_nonneg (sub_nonneg.mpr hf)]
      linarith [gap x a, g.norm_le ha, hx.norm_le]
  by_cases h : ∃ a ∈ A, dist (x : ℂ) a ≤ small(R)
  · obtain ⟨a, ha, hd⟩ := h
    have hp := dist_pos_puncture x ha
    let u := rad small(R) a x
    have hu : dist u a = small(R) := rad_dist (by linarith) hp
    have hu' : ‖u‖ ≤ big(R) := by linarith [gap u a, g.norm_le ha]
    have hs (b) (hb : b ∈ A) (hne : a ≠ b) : 4 * (1 / R) ≤ dist a b := by
      rw [← mul_div_assoc, mul_one]
      exact g.sep ha hb hne
    refine ⟨u, hu', ?_, ?_, fun h => (hf h).elim, ?_⟩
    · intro b hb
      by_cases h : a = b
      · subst b; exact hu.ge
      · linarith [hs b hb h, tl a u b]
    · intro b hb hd'
      have he : a = b := by
        by_contra h
        linarith [hs b hb h, tl a x b]
      rw [← he]
    · intro hx b hb
      unfold u
      rw [rad_move _ hp, abs_of_nonpos (sub_nonpos.mpr hd)]
      linarith [hx.le_dist ha, hx.le_dist hb]
  · push Not at h
    refine ⟨x, le_of_not_ge hf, fun a ha => (h a ha).le, ?_, fun h => (hf h).elim, ?_⟩
    · exact fun a ha hd => ((h a ha).not_ge hd).elim
    · intro hx a ha; rw [dist_self]; positivity

/-! ## Grid markers -/

private structure Mark (R : ℝ) (x : U A) where
  pt : U A
  grid : GridPoint ⌈R ^ 3⌉₊ ⌈R ^ 5⌉₊ pt
  c : ℂ
  clip : Clip R x c
  snap : dist c (pt : ℂ) ≤ 1 / R / 100
  core : InCore R pt

private lemma exists_mark (g : Geometry A R) (x : U A) :
    Nonempty (Mark R x) := by
  obtain ⟨c, hc⟩ := exists_clip g x
  have hr := g.large
  have hi := one_div_pos.mpr g.pos
  have hi' := one_div_le_one_div_of_le one_pos g.one_le
  have h2 : 100 ≤ R ^ 2 := hr.trans (le_self_pow₀ g.one_le (by decide))
  have h3 : (⌈R ^ 3⌉₊ : ℝ) ≤ 2 * (R ^ 3) :=
    (Nat.ceil_lt_add_one (pow_nonneg g.pos.le 3)).le.trans
      (by linarith [one_le_pow₀ (n := 3) g.one_le])
  have h4 : 1 ≤ R ^ 4 := one_le_pow₀ g.one_le
  have hb : ‖c‖ * (⌈R ^ 3⌉₊ : ℝ) + 1 ≤ R ^ 5 := calc
    _ ≤ R * (2 * (R ^ 3)) + 1 := by gcongr; linarith [hc.norm]
    _ ≤ R ^ 4 * 3 := by linarith
    _ ≤ _ := by rw [pow_succ _ 4]; gcongr; linarith
  have hr' := g.pos
  obtain ⟨z, hz, hd⟩ := GridPoint.exists_near c (by positivity) (hb.trans (Nat.le_ceil _))
  have hd' : dist c z ≤ 1 / R / 100 := by
    rw [div_div]
    have h : R * 100 ≤ R ^ 3 := by rw [pow_succ, mul_comm _ R]; gcongr
    exact hd.trans (one_div_le_one_div_of_le (by positivity) (h.trans (Nat.le_ceil _)))
  have hn : ‖z‖ ≤ R := by
    linarith only [hr, hi', gap' c z, hc.norm, hd']
  have hs (a) (ha : a ∈ A) : 1 / R ≤ dist z a := by
    linarith only [tr c z a, hc.dist_ge a ha, hd', hi]
  exact ⟨⟨⟨z, mem_U_of_separated hr' hs⟩, hz, c, hc, hd', hn, fun {_} => hs _⟩⟩

private lemma edge_of_left (hx : InCore R x) (hy : InCore R y)
    (h : ∀ a ∈ A, dist (x : ℂ) y ≤ dist (x : ℂ) a / 3) :
    Edge R x y := by
  refine ⟨hx, hy, ?_, ?_⟩
  · intro a ha; rw [Subtype.dist_eq]; linarith [h a ha, dist_pos_puncture x ha]
  · intro a ha; rw [Subtype.dist_eq]; linarith [h a ha, tr x y a]

private lemma Mark.close (M : Mark R x) (hx : InCore R x) (ha : a ∈ A) :
    dist (x : ℂ) M.pt ≤ dist (x : ℂ) a / 9 := by
  linarith [tr x M.c M.pt, M.clip.close hx a ha, M.snap, hx.le_dist ha, dist_pos_puncture x ha]

private lemma Mark.edge (M : Mark R x) (hx : InCore R x) :
    Edge R x M.pt :=
  edge_of_left hx M.core fun _ ha => by linarith [M.close hx ha, dist_pos_puncture x ha]

/-- A scale-free tiny edge. -/
private structure Tiny (x y : U A) : Prop where
  left {a : ℂ} : a ∈ A → dist (x : ℂ) y ≤ dist (x : ℂ) a / 32
  right {a : ℂ} : a ∈ A → dist (x : ℂ) y ≤ dist (y : ℂ) a / 32

private lemma Tiny.symm (h : Tiny x y) : Tiny y x :=
  ⟨fun ha => (dist_comm ..).trans_le (h.right ha),
    fun ha => (dist_comm ..).trans_le (h.left ha)⟩

private structure Square (M : Mark R x) (N : Mark R y) : Prop where
  edge : Edge R M.pt N.pt
  hull : ∃ s : Set ℂ, Convex ℝ s ∧ s ⊆ U A ∧
    (x : ℂ) ∈ s ∧ (y : ℂ) ∈ s ∧ (M.pt : ℂ) ∈ s ∧ (N.pt : ℂ) ∈ s

private lemma Square.symm {M : Mark R x} {N : Mark R y} (h : Square M N) :
    Square N M := by
  obtain ⟨s, hs, hU, hx, hy, hM, hN⟩ := h.hull
  exact ⟨h.edge.symm, s, hs, hU, hy, hx, hN, hM⟩

private lemma Tiny.mem (h : Tiny x y) : (y : ℂ) ∈ bubble x :=
  mem_bubble.mpr fun _ ha => by linarith [h.left ha, dist_pos_puncture x ha]

private lemma square_core (M : Mark R x) (N : Mark R y) (h : Tiny x y)
    (hx : InCore R x) (hy : InCore R y) : Square M N := by
  have hN (a) (ha : a ∈ A) : dist (x : ℂ) N.pt ≤ dist (x : ℂ) a / 6 := by
    linarith [tr x y N.pt, h.left ha, N.close hy ha, tl y x a, dist_pos_puncture x ha]
  refine ⟨edge_of_left M.core N.core ?_, _, convex_bubble x, bubble_subset x,
    self_mem_bubble x, h.mem, (M.edge hx).mem_bubble, mem_bubble.mpr ?_⟩
  · intro a ha
    linarith [tl M.pt x N.pt, M.close hx ha, hN a ha, tr x M.pt a, dist_pos_puncture x ha]
  · intro a ha; linarith [hN a ha, dist_pos_puncture x ha]

/-- At a finite puncture both clips are radial projections.
The ball about the projection of x, radius equal to the clipping
radius, works as the convex region for comparing segments. -/
private lemma square_hole (M : Mark R x) (N : Mark R y) (h : Tiny x y)
    (ha : a ∈ A) (hx : dist (x : ℂ) a < 1 / R) : Square M N := by
  have hp := dist_pos_puncture x ha
  have hx' : dist (x : ℂ) a ≤ small(R) := by linarith
  have hy' : dist (y : ℂ) a ≤ small(R) := by linarith [h.left ha, tl y x a]
  have hd : dist M.c N.c ≤ small(R) / 10 := by
    rw [M.clip.hole a ha hx', N.clip.hole a ha hy']
    exact rad_pair (by linarith) hp (by linarith [h.left ha])
  have hxmov : dist (x : ℂ) M.c = small(R) - dist (x : ℂ) a := by
    rw [M.clip.hole a ha hx', rad_move _ hp, abs_of_nonpos (sub_nonpos.mpr hx'), neg_sub]
  have hp' := hp.trans hx
  have hN : dist M.c N.pt ≤ (1 / R) / 8 := by
    linarith only [hp', hd, N.snap, tr M.c N.c N.pt]
  have e : Edge R M.pt N.pt := .of_dist M.core N.core (by
    rw [Subtype.dist_eq]
    linarith only [hp', tl M.pt M.c N.pt, M.snap, hN])
  refine ⟨e, _, convex_ball M.c small(R), ?_, ?_, ?_, ?_, ?_⟩
  · exact fun z hz h => (M.clip.dist_ge z h).not_gt (Metric.mem_ball'.mp hz)
  · rw [Metric.mem_ball, hxmov]; linarith only [hp]
  · rw [Metric.mem_ball]
    linarith only [tl y x M.c, hxmov, hp, h.left ha]
  · rw [Metric.mem_ball']; linarith only [M.snap, hp']
  · rw [Metric.mem_ball']; linarith only [hN, hp']

/-- At infinity also radial projection. The bubble at x works. -/
private lemma square_far (M : Mark R x) (N : Mark R y) (h : Tiny x y)
    (g : Geometry A R) (hne : A.Nonempty) (hx : R < ‖(x : ℂ)‖) :
    Square M N := by
  have hr := g.large
  have hs : (1 / R) / 100 ≤ R / 100 := by
    linarith [one_div_le_one_div_of_le one_pos g.one_le]
  have hp : 0 < dist (x : ℂ) 0 := by rw [dist_zero_right]; linarith
  have hxy : dist (x : ℂ) y ≤ ‖(x : ℂ)‖ / 20 := by
    obtain ⟨a, ha⟩ := hne
    have ht := tt x 0 a
    rw [dist_zero_right, dist_zero_right] at ht
    linarith [h.left ha, g.norm_le ha]
  have hx' : big(R) ≤ ‖(x : ℂ)‖ := by linarith
  have hy' : big(R) ≤ ‖(y : ℂ)‖ := by linarith [gap x y]
  have hd : dist M.c N.c ≤ big(R) / 10 := by
    rw [M.clip.far hx', N.clip.far hy']
    exact rad_pair (by linarith) hp (by rwa [dist_zero_right])
  have hxmov : dist (x : ℂ) M.c = ‖(x : ℂ)‖ - big(R) := by
    rw [M.clip.far hx', rad_move _ hp, dist_zero_right, abs_of_nonneg (sub_nonneg.mpr hx')]
  have he : dist (M.pt : ℂ) N.pt ≤ R / 8 := by
    linarith only [tl M.pt M.c N.pt, tr M.c N.c N.pt, M.snap, N.snap, hr, hs, hd]
  have hM (a) (ha : a ∈ A) : dist (x : ℂ) M.pt ≤ dist (x : ℂ) a - R / 2 := by
    linarith only [tr x M.c M.pt, M.snap, hxmov, gap x a, g.norm_le ha, hr, hs]
  refine ⟨edge_of_left M.core N.core ?_, _, convex_bubble x, bubble_subset x,
    self_mem_bubble x, h.mem, mem_bubble.mpr ?_, mem_bubble.mpr ?_⟩
  · intro a ha
    linarith only [he, tr x M.pt a, hM a ha, hr]
  · intro a ha; linarith only [hM a ha, hr]
  · intro a ha; linarith only [tr x M.pt N.pt, hM a ha, he, hr]

private lemma square (g : Geometry A R) (M : Mark R x) (N : Mark R y) (h : Tiny x y) :
    Square M N := by
  by_cases hne : A.Nonempty
  · have half {x y : U A} (M : Mark R x) (N : Mark R y) (h : Tiny x y) :
        InCore R x ∨ Square M N := by
      by_cases hf : R < ‖(x : ℂ)‖
      · exact .inr (square_far M N h g hne hf)
      by_cases hh : ∃ a ∈ A, dist (x : ℂ) a < 1 / R
      · obtain ⟨_, ha, hx⟩ := hh
        exact .inr (square_hole M N h ha hx)
      exact .inl ⟨not_lt.mp hf, fun ha => not_lt.mp fun hx => hh ⟨_, ha, hx⟩⟩
    exact (half M N h).elim (fun hx =>
      (half N M h.symm).elim (square_core M N h hx) Square.symm) id
  · exact ⟨edge_of_left M.core N.core (fun a ha => (hne ⟨a, ha⟩).elim),
      univ, convex_univ, fun z _ hz => hne ⟨z, hz⟩, trivial, trivial, trivial, trivial⟩

private lemma Square.eq_direct {M : Mark R x} {N : Mark R y} (h : Square M N) :
    (direct M.pt x).trans ((direct x y).trans (direct y N.pt)) = direct M.pt N.pt := by
  obtain ⟨_, hs, hU, hx, hy, hM, hN⟩ := h.hull
  rw [direct_trans hs hU hx hy hN, direct_trans hs hU hM hx hN]

private lemma tiny_link (e : Edge R x y) :
    Link (fun _ => True) Tiny 32 (direct x y) := by
  have hmargin (u : U A) (hu : (u : ℂ) ∈ segment ℝ (x : ℂ) y)
      (a) (ha : a ∈ A) : dist x y ≤ dist (u : ℂ) a := by
    have hd : dist (x : ℂ) u ≤ dist x y :=
      Metric.mem_closedBall'.mp ((convex_closedBall (x : ℂ) (dist x y)).segment_subset
        (Metric.mem_closedBall_self dist_nonneg) (Metric.mem_closedBall'.mpr le_rfl) hu)
    linarith [e.left ha, tr x u a]
  refine Link.subdivide (by decide) e.segment_subset (by simp) ?_
  intro u v hu hv hd
  norm_num at hd
  exact ⟨fun ha => hd.trans (by gcongr; exact hmargin u hu _ ha),
    fun ha => hd.trans (by gcongr; exact hmargin v hv _ ha)⟩

/-! ## Bounded paths to the markers -/

private lemma stable {X : Type*} (s : Finset X) (P : ℕ → X → Prop)
    (hstep : ∀ n, ∀ x ∈ s, P n x → P (n + 1) x) :
    ∃ n ≤ s.card, ∀ x ∈ s, P (n + 1) x → P n x := by
  classical
  by_contra! h
  have hlo (n : ℕ) (hn : n ≤ s.card + 1) : n ≤ (s.filter (P n)).card := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      obtain ⟨x, hx, hx', hx''⟩ := h n (by omega)
      refine Nat.lt_of_le_of_lt (ih (by omega)) (Finset.card_lt_card ⟨?_, ?_⟩)
      · intro y hy
        obtain ⟨hy, hy'⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨hy, hstep n y hy hy'⟩
      · exact fun hh => hx'' (Finset.mem_filter.mp (hh (Finset.mem_filter.mpr ⟨hx, hx'⟩))).2
  exact Nat.not_succ_le_self _ ((hlo _ le_rfl).trans (Finset.card_filter_le ..))

private lemma tiny_induction (P : U A → Prop) (hx : P x)
    (hstep : ∀ x y, Tiny x y → P x → P y) :
    ∀ y, P y := by
  have hlink {x y : U A} {n : ℕ} {p : πpath x y}
      (h : Link (fun _ => True) Tiny n p) (h₀ : P x) : P y := by
    induction h with
    | refl => exact h₀
    | step _ _ h ih => exact hstep _ _ h ih
  have hshort {y : U A} {p : πpath x y} {R : ℝ} {n : ℕ} (h : Short R n p) : P y := by
    induction h with
    | refl => exact hx
    | step _ e ih => exact hlink (tiny_link e) ih
  intro y
  obtain ⟨_, _, _, h⟩ := exists_short (direct x y)
  exact hshort h

variable {b : U A}

private lemma marker_nodes (g : Geometry A R) (M : ∀ x : U A, Mark R x) :
    ∃ s : Finset (U A), (s.card : ℝ) ≤ R ^ 12 ∧
      ∀ y, y ∈ s ↔ ∃ x, (M x).pt = y := by
  classical
  let t := GridPoint.points ⌈R ^ 3⌉₊ ⌈R ^ 5⌉₊
  let s := (t.image (toU A)).filter fun y => ∃ x, (M x).pt = y
  refine ⟨s, ?_, ?_⟩
  · have h : s.card ≤ (2 * ⌈R ^ 5⌉₊ + 1) ^ 2 :=
      (Finset.card_filter_le ..).trans
        (Finset.card_image_le.trans (GridPoint.card_points ..))
    have h' : 2 * (⌈R ^ 5⌉₊ : ℝ) + 1 ≤ R ^ 6 := calc
      _ ≤ R ^ 5 * 5 := by
        linarith [Nat.ceil_lt_add_one (pow_nonneg g.pos.le 5),
          one_le_pow₀ (n := 5) g.one_le]
      _ ≤ _ := by
        rw [pow_succ _ 5]
        exact mul_le_mul_of_nonneg_left (by linarith [g.large]) (pow_nonneg g.pos.le _)
    refine (Nat.cast_le (α := ℝ) |>.mpr h).trans ?_
    push_cast
    exact (pow_le_pow_left₀ (by positivity) h' 2).trans_eq (pow_mul R 6 2).symm
  · intro y
    rw [Finset.mem_filter]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    obtain ⟨x, rfl⟩ := h
    exact Finset.mem_image.mpr ⟨_, (GridPoint.mem_points _).mpr (M x).grid, toU_coe _⟩

/-- Stems of a common short length to all markers, depending only
on the marker, and using the direct path to b's marker. -/
private lemma stems (g : Geometry A R) (hb : InCore R b) (M : ∀ x : U A, Mark R x)
    (s : Finset (U A)) (hs : ∀ y, y ∈ s ↔ ∃ x, (M x).pt = y) :
    ∃ n ≤ s.card + 1, ∃ j : ∀ y, πpath b y,
      j (M b).pt = direct b (M b).pt ∧ ∀ y ∈ s, Link (Vertex R b) (Edge R) n (j y) := by
  classical
  let P (n : ℕ) (y : U A) :=
    ∃ p : πpath b y, Link (Vertex R b) (Edge R) (n + 1) p
  have hstep : ∀ n, ∀ y ∈ s, P n y → P (n + 1) y := by
    intro n y hy
    obtain ⟨x, rfl⟩ := (hs y).mp hy
    rintro ⟨_, hp⟩
    exact ⟨_, hp.step (fun _ => .inr (M x).grid) (.refl (M x).core)⟩
  obtain ⟨n, hn, hstab⟩ := stable s P hstep
  have hbase : Link (Vertex R b) (Edge R) (n + 1) (direct b (M b).pt) :=
    (Link.one ((M b).edge hb)).mono_length (Nat.succ_pos n) (.inr (M b).grid) (.refl (M b).core)
  have hreach : ∀ x, P n (M x).pt := by
    refine tiny_induction _ (x := b) ⟨_, hbase⟩ ?_
    rintro x y h ⟨_, hp⟩
    exact hstab _ ((hs _).mpr ⟨y, rfl⟩)
      ⟨_, hp.step (fun _ => .inr (M x).grid) (square g (M x) (M y) h).edge⟩
  have hj (y : U A) : ∃ p : πpath b y, (y = (M b).pt → p = direct b y) ∧
      (y ∈ s → Link (Vertex R b) (Edge R) (n + 1) p) := by
    by_cases he : y = (M b).pt
    · subst y; exact ⟨_, fun _ => rfl, fun _ => hbase⟩
    by_cases hy : y ∈ s
    · obtain ⟨x, rfl⟩ := (hs y).mp hy
      obtain ⟨p, hp⟩ := hreach x
      exact ⟨p, fun h => (he h).elim, fun _ => hp⟩
    exact ⟨direct b y, fun _ => rfl, fun h => (hy h).elim⟩
  choose j h₁ h₂ using hj
  exact ⟨n + 1, by omega, j, h₁ _ rfl, h₂⟩

/-! ## Alphabet -/

private lemma reverse {x y : U A} {p : πpath x y}
    (h : Link (Vertex R b) (Edge R) n p) :
    Link (Vertex R b) (Edge R) n p.symm :=
  h.symm (fun _ _ => Edge.symm)

private lemma pad {x : U A} {p : πpath b x}
    (h : Link (Vertex R b) (Edge R) n p) (hb : InCore R b) (hn : n ≤ m) :
    Link (Vertex R b) (Edge R) m p := by
  rw [← πpath.symm_symm p]
  exact reverse ((reverse h).mono_length hn (.inl rfl) (.refl hb))

/-- Suffices to handle tiny edges. Take 32-letter words. -/
private lemma of_alphabet (g : Geometry A R) (hb : InCore R b)
    (L : Finset (πpath b b)) (k : ∀ x, πpath b x)
    (hcard : (L.card : ℝ) ≤ R ^ 24) (hsymm : ∀ p ∈ L, p.symm ∈ L)
    (hgrid : ∀ p ∈ L, Link (Vertex R b) (Edge R) n p) (hn : 32 * n ≤ ⌈R ^ 30⌉₊)
    (hk : k b = .refl b)
    (hkgrid : ∀ x, InCore R x → Link (Vertex R b) (Edge R) ⌈R ^ 30⌉₊ (k x))
    (ht : ∀ x y, Tiny x y → rebase k (direct x y) ∈ L) :
    Nonempty (Carrier R b) := by
  -- Abstract the numeral to avoid reducing `words` at a concrete length.
  obtain ⟨t, ht'⟩ : ∃ t : ℕ, t = 32 := ⟨_, rfl⟩
  rw [← ht'] at hn
  refine ⟨{
    geometry := g
    base := hb
    letters := words L t
    card_letters := ?_
    letter_grid := ?_
    symm_mem := words_symm (n := t) (L := L) hsymm
    spoke := k
    spoke_grid := hkgrid _
    spoke_base := hk
    edge := fun e =>
      (show Link (fun _ => True) Tiny t (direct _ _) from ht'.symm ▸ tiny_link e).rebase_words k ht
  }⟩
  · calc
      _ ≤ (L.card : ℝ) ^ t := by exact_mod_cast card_words L t
      _ ≤ (R ^ 24) ^ t := pow_le_pow_left₀ (by positivity) hcard t
      _ ≤ _ := by rw [← pow_mul, ht']; exact pow_le_pow_right₀ g.one_le (by decide)
  · intro p hp
    refine pad ?_ hb hn
    refine words_induction (P := fun m => Link (Vertex R b) (Edge R) (m * n)) ?_ ?_ hp
    · rw [zero_mul]; exact Link.refl
    · intro m p hp q hq
      rw [Nat.succ_mul]
      exact hp.trans (hgrid q hq) (.inl rfl)

private lemma exists_carrier (g : Geometry A R) (hb : InCore R b) :
    Nonempty (Carrier R b) := by
  classical
  -- Markers and stems
  let M (x) := (exists_mark g x).some
  obtain ⟨s, hcard, hs⟩ := marker_nodes g M
  have hM (x) : (M x).pt ∈ s := (hs _).mpr ⟨x, rfl⟩
  have hv (y) (hy : y ∈ s) : Vertex R b y := by
    obtain ⟨x, rfl⟩ := (hs y).mp hy
    exact .inr (M x).grid
  obtain ⟨n, hn, j, hj₀, hj⟩ := stems g hb M s hs
  have hlen : 32 * (n + 1 + n) ≤ ⌈R ^ 30⌉₊ := by
    have h₁ : (n : ℝ) ≤ s.card + 1 := by exact_mod_cast hn
    have h₂ : 160 ≤ R ^ 18 := calc
      _ ≤ (100 : ℝ) ^ 2 := by norm_num
      _ ≤ R ^ 2 := pow_le_pow_left₀ (by norm_num) g.large _
      _ ≤ _ := pow_le_pow_right₀ g.one_le (by decide)
    rw [← Nat.cast_le (α := ℝ)]
    push_cast
    calc
      _ ≤ R ^ 12 * 160 := by linarith [one_le_pow₀ (n := 12) g.one_le]
      _ ≤ R ^ (12 + 18) := by rw [pow_add]; gcongr
      _ ≤ _ := Nat.le_ceil _
  -- Letters indexed by edges between markers
  let pairs := (s ×ˢ s).filter (fun p => Edge R p.1 p.2)
  let L := pairs.image (fun p => rebase j (direct p.1 p.2))
  have hL (p) :
      p ∈ L ↔ ∃ x y, (x ∈ s ∧ y ∈ s) ∧ Edge R x y ∧ rebase j (direct x y) = p := by
    simp [L, pairs, and_assoc]
  -- Spoke: by stem to marker, then directly to the point
  let k (x) := (j (M x).pt).trans (direct (M x).pt x)
  refine of_alphabet g hb L k ?_ ?_ ?_ hlen ?_ ?_ ?_
  · have h : L.card ≤ s.card * s.card :=
      Finset.card_image_le.trans ((Finset.card_filter_le ..).trans_eq (Finset.card_product ..))
    refine (Nat.cast_le.mpr h).trans ?_
    rw [Nat.cast_mul, show 24 = 12 + 12 from rfl, pow_add]
    gcongr
  · intro p hp
    obtain ⟨x, y, ⟨hx, hy⟩, e, rfl⟩ := (hL _).mp hp
    refine (hL _).mpr ⟨y, x, ⟨hy, hx⟩, e.symm, ?_⟩
    rw [← rebase_symm, direct_symm]
  · intro p hp
    obtain ⟨x, y, ⟨hx, hy⟩, e, rfl⟩ := (hL _).mp hp
    rw [rebase, ← trans_assoc]
    exact ((hj x hx).step (fun _ => hv x hx) e).trans (reverse (hj y hy)) (hv y hy)
  · dsimp [k]
    rw [hj₀, ← direct_symm b _, trans_symm]
  · intro x hx
    exact pad
      ((hj _ (hM x)).step (fun _ => hv _ (hM x)) ((M x).edge hx).symm)
      hb (by omega)
  · intro x y h
    have hsq := square g (M x) (M y) h
    refine (hL _).mpr ⟨_, _, ⟨hM x, hM y⟩, hsq.edge, ?_⟩
    rw [← hsq.eq_direct]
    simp [rebase, k, direct_symm]

end CarrierProof

public theorem CarrierClaim.assemblyStep : CarrierClaim :=
  ⟨CarrierProof.exists_carrier⟩

end OAI.NumberTheory.Transcendence.Curves.Kernel
