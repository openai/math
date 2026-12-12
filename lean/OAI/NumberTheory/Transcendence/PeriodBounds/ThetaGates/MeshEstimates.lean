module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.SplitCoordinates
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.TorusGrids
import OAI.NumberTheory.Transcendence.Exponential.Flow.IntVec
import OAI.NumberTheory.Transcendence.Shared.Cover

/-!
# Snowfall: mesh estimates

Grids uniform over labels and changes of coordinates.
Count near exceptional loci by packing squares (Shared.Cover).
-/

@[expose] public section

noncomputable section

open Metric Filter Set
open scoped Matrix MatrixGroups Topology UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

lemma gap_nonneg (v) : 0 ≤ gap v := infDist_nonneg

lemma gap_le (v) (u) : gap v ≤ dist v (inc u) := infDist_le_dist_of_mem (mem_range_self _)

lemma gap_le_half (v) : gap v ≤ 1/2 :=
  (gap_le v (fun i => round (v i))).trans
    ((dist_pi_le_iff (by norm_num)).mpr (fun _ => abs_sub_round _))

lemma gap_pos {v} : 0 < gap v ↔ v ∉ range inc :=
  (inc_isometry.isClosedEmbedding.isClosed_range.notMem_iff_infDist_pos (range_nonempty _)).symm

lemma gap_attains (v) : ∃ u, gap v = dist v (inc u) := by
  simpa [gap] using inc_isometry.isClosedEmbedding.isClosed_range.exists_infDist_eq_dist
    (range_nonempty _) v

lemma gap_shift (v) (n) : gap (v + inc n) = gap v := by
  apply le_antisymm
  · obtain ⟨u,h⟩ := gap_attains v
    rw [h, ← dist_add_right _ _ (inc n), ← inc_add]
    exact gap_le ..
  · obtain ⟨u,h⟩ := gap_attains (v + inc n)
    rw [h, ← dist_sub_right _ _ (inc n), add_sub_cancel_right, ← inc_sub]
    exact gap_le ..

private lemma scaled_d (v) {c : ℝ} (hc : 0 < c) (z) :
    dist v (c⁻¹ • inc z) = dist (c • v) (inc z) / c := by
  rw [eq_div_iff hc.ne', mul_comm, ← Real.norm_of_nonneg hc.le, ← dist_smul₀]
  rw [Real.norm_of_nonneg hc.le, smul_inv_smul₀ hc.ne']

lemma gap_scaled (v) (c : ℝ) (hc : 0 < c) :
    IsLeast (range fun z => dist v (c⁻¹ • inc z)) (gap (c • v) / c) := by
  obtain ⟨u,h⟩ := gap_attains (c • v)
  refine ⟨⟨u, (scaled_d _ hc u).trans (by rw [h])⟩, ?_⟩
  rintro _ ⟨z,rfl⟩
  dsimp only
  rw [scaled_d _ hc]
  exact div_le_div_of_nonneg_right (gap_le ..) hc.le

variable {n : ℕ} [NeZero n]

lemma pitch_pos (n : ℕ) [NeZero n] : (0:ℝ) < n := by exact_mod_cast NeZero.pos n

lemma lattice_space {x : Plane ℝ} (den : (n:ℝ) • x ∈ range inc) (ne : x ≠ 0) :
    1 / n ≤ ‖x‖ := by
  have h : OAI.NumberTheory.Transcendence.Exponential.Flow.IsIntVec ((n:ℝ) • x) := by
    obtain ⟨v,e⟩ := den
    rw [← e]; exact OAI.NumberTheory.Transcendence.Exponential.Flow.IsIntVec.cast v
  rw [div_le_iff₀' (pitch_pos _)]
  simpa [norm_smul] using h.one_le_norm (smul_ne_zero (pitch_pos n).ne' ne)

/-- Minimal distance for a fixed denominator. -/
lemma gap_mesh {v : Plane ℝ} (den : (n:ℝ) • v ∈ range inc) (ne : v ∉ range inc) :
    1 / n ≤ gap v := by
  obtain ⟨u,e⟩ := gap_attains v
  obtain ⟨z,h⟩ := den
  rw [e, dist_eq_norm]
  exact lattice_space ⟨z - n • u, by rw [inc_sub, inc_nsmul, h, smul_sub]⟩
    (sub_ne_zero.mpr (fun h => ne ⟨u,h.symm⟩))

lemma freq_gap {p : Plane (ZMod n)} (hp : p ≠ 0) : 1 / n ≤ gap (frac p) := by
  apply gap_mesh
  · rw [frac_scale, ← inc_token]; exact mem_range_self _
  · rintro ⟨u,e⟩
    have h := frac_scale p
    rw [← e, ← inc_nsmul, ← inc_token, inc_isometry.injective.eq_iff] at h
    apply hp
    rw [← red_token p, ← h, red_nsmul]

lemma Level.coord_gap (l : Level) (b f) :
    1 / (3*l.M) ≤ gap ((2:ℝ) • l.coord b f) := by
  rw [← Nat.cast_ofNat (n := 3), ← Nat.cast_mul]
  refine gap_mesh ?_ (l.double_not_mem b f)
  obtain ⟨z,e⟩ := l.denom b f
  refine ⟨2 • z, ?_⟩
  rw [inc_nsmul, e, smul_comm]
  push_cast
  rfl

lemma unitShift.sep (v) {x y : Plane (ZMod n)} (hne : x ≠ y) :
    1 / n ≤ dist (unitShift v x) (unitShift v y) := by
  rw [dist_eq_norm]
  apply lattice_space _ (sub_ne_zero.mpr ((unitShift.inj v).ne hne))
  rw [unitShift.sub]
  exact ⟨token x - token y, by rw [inc_sub, inc_token, inc_token]⟩

namespace Flakes

open scoped BigOperators
open Real

/-- A normalized distance d measured on mesh points x. -/
structure WeightedMesh (ι : Type) [Fintype ι] (n : ℕ) (d : ι → ℝ) where
  x : ι → Plane ℝ
  cell (i) : unitCell (x i)
  sep {i j} (hne : i ≠ j) : 1 / n ≤ dist (x i) (x j)
  c : ℝ
  scale : c ∈ Icc 1 2
  read (i) : d i = gap (c • x i) / c
  minDist (i) : 1 / (6*n) ≤ d i
  count [Nonempty ι] : (n:ℝ)^2 ≤ 2 * Fintype.card ι

def regular (l : Level) (b) : WeightedMesh l.F l.M (fun f => gap ((2:ℝ) • l.coord b f) / 2) where
  x := l.coord b
  cell := l.coord_cell b
  sep := unitShift.sep _
  c := 2
  scale := by norm_num
  read _ := rfl
  minDist i := by
    refine le_trans ?_ (div_le_div_of_nonneg_right (l.coord_gap b i) (by norm_num))
    rw [div_div, mul_right_comm]; norm_num
  count := by
    intro
    have h : Fintype.card l.F = l.M ^ 2 := by simp [Level.F, Plane]
    rw [h, Nat.cast_pow]
    linarith only [sq_nonneg (l.M : ℝ)]

open scoped Classical in
def frequencies (n : ℕ) [NeZero n] :
    WeightedMesh {p : Plane (ZMod n) // p ≠ 0} n (fun p => gap (frac p.val)) where
  x i := frac i.val
  cell _ := frac_cell _
  sep h := by
    rw [frac_eq, frac_eq]
    exact unitShift.sep _ (fun e => h (Subtype.ext e))
  c := 1
  scale := by norm_num
  read _ := by rw [one_smul, div_one]
  minDist i :=
    (one_div_le_one_div_of_le (pitch_pos n) (by linarith only [pitch_pos n])).trans
      (freq_gap i.property)
  count := by
    intro
    have h : Fintype.card {p : Plane (ZMod n) // p ≠ 0} + 1 = n^2 := by
      simp [Nat.sub_add_cancel (show 1 ≤ n^2 from pow_pos (NeZero.pos n) _)]
    have hp := Fintype.card_pos (α := {p : Plane (ZMod n) // p ≠ 0})
    exact_mod_cast (by omega : n ^ 2 ≤ 2 * Fintype.card {p : Plane (ZMod n) // p ≠ 0})

def cloud : Finset (Plane ℤ) :=
  (isCompact_closedBall 0 3).finite_of_discrete.toFinset

def weight : ℝ := 2 * cloud.card * 8^2

lemma weight_nn : 0 ≤ weight := by unfold weight; positivity

variable {ι : Type} [Fintype ι] {d : ι → ℝ}

namespace WeightedMesh

variable (s : WeightedMesh ι n d)
include s

lemma pos (i) : 0 < d i :=
  lt_of_lt_of_le (by have := pitch_pos n; positivity) (s.minDist i)

omit [NeZero n] in
lemma small (i) : d i ≤ 1 := by
  rw [s.read]
  exact (div_le_self (gap_nonneg _) s.scale.1).trans ((gap_le_half _).trans (by norm_num))

omit [NeZero n] in
lemma flakes (i) : ∃ z ∈ cloud, d i = dist (s.x i) (s.c⁻¹ • inc z) := by
  have hc : 0 < s.c := lt_of_lt_of_le zero_lt_one s.scale.1
  obtain ⟨z,h⟩ := gap_attains (s.c • s.x i)
  have hb : ‖s.c • s.x i‖ ≤ 2 := by
    rw [norm_smul, norm_of_nonneg hc.le]
    exact (mul_le_of_le_one_right hc.le (unitCell_norm (s.cell i))).trans s.scale.2
  refine ⟨z, ?_, ?_⟩
  · simp only [cloud,Finite.mem_toFinset, mem_closedBall, dist_zero_right, ← inc_norm]
    rw [dist_comm, dist_eq_norm] at h
    linarith only [hb, h, gap_le_half (s.c • s.x i), norm_sub_norm_le (inc z) (s.c • s.x i)]
  rw [s.read, h, scaled_d _ hc]

/-- Count mesh squares near one point, then use the minimum-distance threshold. -/
lemma points (y : Plane ℝ) (r : ℝ) (hr : 1 / (6*n) ≤ r) :
    ((Finset.univ.filter fun i => dist (s.x i) y ≤ r).card : ℝ) ≤ (8*r*n)^2 := by
  have hn := pitch_pos n
  have h : 0 ≤ r := le_trans (by positivity) hr
  refine (Packing.card_le (one_div_pos.mpr hn) h _ s.x y
    (fun _ hi => (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ => s.sep)).trans ?_
  have : Module.finrank ℝ (Plane ℝ) = 2 := by simp [Plane]
  rw [this, one_div, div_inv_eq_mul]
  exact pow_le_pow_left₀ (by positivity) (by
    linarith only [(div_le_iff₀ (by positivity)).mp hr]) _

lemma counts (r : ℝ) :
    (𝔼 i, if d i ≤ r then (1:ℝ) else 0) ≤ weight * r^2 := by
  classical
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole]
  let A := Finset.univ.filter fun i => d i ≤ r
  change (A.card : ℝ) / _ ≤ _
  rcases A.eq_empty_or_nonempty with h|⟨i,hi⟩
  · rw [h]; simpa using mul_nonneg weight_nn (sq_nonneg r)
  have hr := (s.minDist i).trans (Finset.mem_filter.mp hi).2
  have : Nonempty ι := ⟨i⟩
  rw [div_le_iff₀ (by positivity)]
  let B z := Finset.univ.filter fun i => dist (s.x i) (s.c⁻¹ • inc z) ≤ r
  have sub : A ⊆ cloud.biUnion B := by
    intro i hi
    obtain ⟨z,hz,e⟩ := s.flakes i
    exact Finset.mem_biUnion.mpr ⟨z,hz, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, e ▸ (Finset.mem_filter.mp hi).2⟩⟩
  calc
    _ ≤ ∑ z ∈ cloud, ((B z).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card sub).trans Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ cloud, (8*r*n)^2 := Finset.sum_le_sum fun _ _ => s.points _ _ hr
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_pow]
      exact le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left s.count (sq_nonneg _)) (by positivity))
        (by rw [weight]; exact le_of_eq (by ring))

lemma tails (t : ℝ) :
    (𝔼 i, if t ≤ -log (d i) then (1:ℝ) else 0) ≤ weight * exp (-2*t) := by
  have e i : t ≤ -log (d i) ↔ d i ≤ exp (-t) := by
    rw [← neg_le_neg_iff, neg_neg, log_le_iff_le_exp (s.pos _)]
  simp_rw [e, show -2*t = -t + -t by ring, exp_add, ← pow_two]
  exact s.counts _

def bound (k : ℕ) := ∑' j : ℕ, (j:ℝ)^k * (weight * exp (-2*(j-1)))

omit s in
private lemma summable (k : ℕ) :
    Summable (fun j : ℕ => (j:ℝ)^k * (weight * exp (-2*(j-1)))) := by
  refine ((Real.summable_pow_mul_exp_neg_nat_mul k (show (0:ℝ) < 2 by norm_num)).mul_right
    (weight * exp 2)).congr (fun j => ?_)
  rw [show -2*((j:ℝ)-1) = -2*↑j + 2 by ring, exp_add]
  ring

lemma moments (k : ℕ) : (𝔼 i, |log (d i)| ^ k) ≤ bound k := by
  let J := Finset.univ.image fun i => ⌈-log (d i)⌉₊
  have wn := weight_nn
  calc
    _ ≤ 𝔼 i, ∑ j ∈ J, (j:ℝ)^k * (if (j:ℝ)-1 ≤ -log (d i) then (1:ℝ) else 0) := by
      apply Finset.expect_le_expect
      intro i hi
      have h := log_nonpos (s.pos i).le (s.small i)
      refine le_trans ?_ (Finset.single_le_sum (fun j _ => by positivity)
        (Finset.mem_image_of_mem _ hi))
      rw [ite_eq_left (sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (neg_nonneg.mpr h))).le,
        mul_one, abs_of_nonpos h]
      exact pow_le_pow_left₀ (neg_nonneg.mpr h) (Nat.le_ceil _) _
    _ ≤ _ := by
      rw [Finset.expect_sum_comm]
      refine le_trans ?_ ((summable k).sum_le_tsum J (fun j _ => by positivity))
      refine Finset.sum_le_sum (fun j _ => ?_)
      rw [← Finset.mul_expect]
      exact mul_le_mul_of_nonneg_left (s.tails _) (by positivity)

end WeightedMesh
end Flakes

open Flakes

theorem grids_holds : Grids where
  quinary _ h := (by decide : ¬ 3 ∣ 5) (Nat.prime_three.dvd_of_dvd_pow h)
  dyadic _ h := (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  refract_level := refract_level
  shift_change := Level.shift_change
  coord_box := Level.coord_cell
  coord_inj := Level.coord_inj
  split_eq := Level.split_eq
  unique _ := digit_unique
  carry := Level.carry
  mesh_transform l b g := IntegralGridChange.mesh g l b
  invertible n g := g.isUnit.map (Int.castRingHom (ZMod n)).mapMatrix
  prime_to_three := Level.prime_to_three
  denom := Level.denom
  gap_shift := gap_shift
  coord_gap := Level.coord_gap
  freq_gap _ := freq_gap
  first := Level.first
  counts := ⟨weight, fun l b r _ => ⟨(regular l b).counts r, (frequencies l.N).counts r⟩⟩
  tails := ⟨weight, fun l b t => ⟨(regular l b).tails t, (frequencies l.N).tails t⟩⟩
  moments k := ⟨WeightedMesh.bound k, fun l b =>
    ⟨(regular l b).moments k, (frequencies l.N).moments k⟩⟩

theorem torusGridLaws_holds [gr : Grids] : TorusGridLaws where
  toGrids := gr
  labels n _ _ _ hh hq := by
    refine ⟨fun a => ⟨_,(inc_token a).symm,red_token _⟩, fun u a => ?_⟩
    rw [red_eq_digit, ← hq]
    exact exists_congr fun v => by rw [← smul_smul, ← smul_add, smul_right_inj hh]
  red_add := red_add
  motion γ n u := by
    rw [← aspect_tilt, ← aspect_tilt, ← IntegralGridChange.red_tilt, ← IntegralGridChange.inc_tilt]
    exact ⟨rfl,rfl⟩
  base_shift := Level.base_shift
  closest := gap_scaled
  gap_bounds _ := ⟨⟨gap_nonneg _, gap_le_half _⟩,gap_pos⟩
  scale_shift n v w u e := ⟨n • u, by rw [e, smul_add, inc_nsmul]⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
