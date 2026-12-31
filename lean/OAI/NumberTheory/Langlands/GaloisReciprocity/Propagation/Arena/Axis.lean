module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation.Arena
import OAI.NumberTheory.Langlands.MixOps
import OAI.Analysis.Langlands.Growth.Tropical
import OAI.NumberTheory.Langlands.Split.SplitLength
import OAI.NumberTheory.Langlands.EvalBasic
import OAI.NumberTheory.Langlands.Book.Book
import OAI.NumberTheory.Langlands.CAT0Sector

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation

/-! # Edge traces and test erasures -/

section
open Real WeightMonodromy.LT.Corner
open scoped Ac

namespace Arena
variable {p : Scale} (a : Arena p)

abbrev Leaf (j i) := Flag (a.edge j i).obj

/-- Trace on a particular edge-row layout. -/
abbrev Track (j i) (c : a.F) (u : a.Leaf j i) :=
  Matches p.b (a.edge j i) c u (p.e 80)

def test (i) := crop (a.edge i i).split (a.pkt.test i)

theorem track_zero (j i) : a.Track j i 0 0 :=
  (Matches.zero (a.edge_ok j i).fine).mono (by tropical [p.large])

variable {a} {x y : a.F}

theorem track_dist {j i} {u v : a.Leaf j i}
    (hx : a.Track j i x u) (hy : a.Track j i y v) :
    |dist u v ^ 2 - dist x y ^ 2| ≤ p.e 50 := by
  have hd := hx.dist_le (a.edge_ok j i).fine hy
  have low : dist x y ≤ p.e 80 + (dist u v + p.e 80) :=
    (dist_triangle ..).trans
      (add_le_add ((dist_comm ..).le.trans hx.fee)
        ((dist_triangle ..).trans (add_le_add (send_dist ..) hy.fee)))
  have h : |dist u v - dist x y| ≤ p.e 80+p.e 80+8*p.b*p.δ := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) p.bp.le) p.δnn
    rw [abs_le]
    constructor <;> linarith only [low, hd, this]
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ dist u v + dist x y)]
  tropical [p.large, h, low, hx.band.diam hy.band p.bp.le (a.edge_ok j i).size,
    dist_nonneg (x := u) (y := v), dist_nonneg (x := x) (y := y)]

private theorem overlap {I J : Type} (E : Layout a.X I) (F : Layout a.X J) (s t)
    (h : rk (part E s ⊓ part F t) ≤ p.err) :
    rk (part (a.P.J.layoutMap E) s ⊓ part (a.P.J.layoutMap F) t) ≤ p.δ ^ 2 := by
  rw [part_map, part_map, ← a.P.exactJ.sub_inf, Sb.rk_eq, (scales a.P).sb_mul, one_mul]
  exact h.trans (le_of_eq (by unfold Scale.err Scale.δ; ring))

theorem low_d2 {i} {u v : ∀ j, a.Leaf i j}
    (hx : ∀ j, a.Track i j x (u j)) (hy : ∀ j, a.Track i j y (v j)) :
    |p.M * dist (a.test i (u i)) (a.test i (v i)) ^ 2 - dist x y ^ 2| ≤ p.e 40 := by
  obtain ⟨j, f, h⟩ := a.pkt.cover i
  let S := (a.edge i j).split
  let d k := dist (crop S (f ⁻¹' {k}) (u j)) (crop S (f ⁻¹' {k}) (v j)) ^ 2
  let t := dist (a.test i (u i)) (a.test i (v i)) ^ 2
  have eq : dist (u j) (v j) ^ 2 = ∑ k, d k := by
    rw [dist_sq_blocks ((hx j).stable.map f) ((hy j).stable.map f)]
    exact Finset.sum_congr rfl fun _ _ => rfl

  have close (k) : |t - d k| ≤ p.e 50 := by
    have h₁ := overlap (a := a) _ _ _ _ (h k).left
    have h₂ := overlap (a := a) _ _ _ _ (h k).right
    have err : sideFee p.b p.δ (p.e 80) ≤ p.e 50 := by
      tropical unfold [sideFee, eraseFee] [p.large]
    refine (abs_sub_le_iff.mpr ⟨?_, ?_⟩).trans err
    · exact sub_le_iff_le_add'.mpr (erase_dist (a.edge_ok _ _) (a.edge_ok _ _)
        h₁ h₂ (hx _) (hx _) (hy _) (hy _))
    · exact sub_le_iff_le_add'.mpr (erase_dist (a.edge_ok _ _) (a.edge_ok _ _)
        h₂ h₁ (hx _) (hx _) (hy _) (hy _))
  have hsum : |p.M * t - dist (u j) (v j) ^ 2| ≤ p.M * p.e 50 := by
    rw [eq]
    simpa [Finset.sum_sub_distrib] using (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (s := Finset.univ) (fun k _ => close k))
  exact (abs_sub_le ..).trans ((add_le_add hsum (track_dist (hx j) (hy j))).trans
    (by tropical [p.large, p.cap]))

theorem low_norm {i} {u : ∀ j, a.Leaf i j}
    (hx : ∀ j, a.Track i j x (u j)) :
    |p.M * dist (a.test i (u i)) 0 ^ 2 - dist x 0 ^ 2| ≤ p.e 40 := by
  simpa only [test, crop_zero] using low_d2 hx (a.track_zero i)

theorem low_pair {i} {u v : ∀ j, a.Leaf i j}
    (hx : ∀ j, a.Track i j x (u j)) (hy : ∀ j, a.Track i j y (v j)) :
    pairing x y ≤ p.M * pairing (a.test i (u i)) (a.test i (v i)) + p.e 39 := by
  have hd := (abs_le.mp (low_d2 hx hy)).2
  rw [dist_sq_eq, dist_sq_eq x y] at hd
  have : 3 * p.e 40 / 2 ≤ p.e 39 := by tropical [p.large]
  linear_combination hd / 2 + (abs_le.mp (low_norm hx)).1 / 2 + (abs_le.mp (low_norm hy)).1 / 2 + this

theorem high_d {i} {u v : ∀ j, a.Leaf j i}
    (hx : ∀ j, a.Track j i x (u j)) (hy : ∀ j, a.Track j i y (v j))
    (h : dist x y ≤ 2^10 * p.ε) :
    dist (a.test i (u i)) (a.test i (v i)) ≤ 2^28 * p.ε / √p.M := by
  obtain ⟨j, n, t, hn, dis, ok⟩ := a.pkt.many i
  refine (erase (a.edge_ok i i) (a.edge_ok j i)
    ⟨n, t, hn, dis, fun k => ⟨overlap _ _ _ _ (ok k).left, overlap _ _ _ _ (ok k).right⟩⟩
    (hx _) (hx _) (hy _) (hy _) h).trans ?_
  tropical unfold [home, sideFee, eraseFee] [p.large, p.eps, p.m, p.cap]

end Arena
end

/-! # The two local responses to permutations -/

section
open Real WeightMonodromy.LT.Corner
open scoped Ac

namespace Arena
variable {p : Scale} (a : Arena p)

def flipped (j i) (e) := a.w.y ((a.pkt.low j).label (Prod.fst e)) ((a.pkt.high i).label e.2)

def red (j i) := a.ink j i (a.flipped j i)

private theorem part_length {I : Type} [Fintype I] {Z : a.C} (S : Split Z I) (s : Set I) :
    (∑ i, s.indicator (fun i => len a.C (S.block i).obj) i) = rk (S.part s) := by
  classical
  have h := S.len_part_finset (len a.C) s.toFinset
  rw [Set.coe_toFinset] at h
  change _ = (len a.C).sb _
  rw [h, Finset.sum_indicator_eq_sum_filter]
  rw [show (Finset.univ.filter fun i => i ∈ s) = s.toFinset from by ext; simp]
  rfl

variable [Panel.EvalAPI]

private theorem mix_zero {I : Type} [Fintype I] {Z : a.C} (S : Split Z I) :
    a.P.mix S (fun _ => 0) = 0 := by
  rw [← a.P.evalSpec.split, a.P.evalSpec.split_const, Book.map_zero]

private theorem clipped (j i) {f} (h : a.P.Calm f 1) :
    dist (a.P.mix (a.pkt.edge j i).split f) (a.ink j i f) ≤ p.e 10 := by
  refine (shade_small (A := 1000*1) p.bp ?_).trans (by tropical [p.large])
  rw [← a.P.evalSpec.split]
  exact a.P.evalSpec.thin (.split _ zero_lt_one le_rfl
    (small_layout a.stage.len_X.le (a.edge_fine j i))) h

variable [Panel.BookAPI]

omit [Panel.EvalAPI] in
private theorem norm_y (Z : a.C) (l h) :
    dist (a.P.book Z (a.w.y l h)) 0 ^ 2 = len a.C Z := by
  rw [a.norm_square, Play.y, BookPoint.energy_comap, a.ready.ex, mul_one]

omit [Panel.EvalAPI] in
private theorem price (Z : a.C) (l h) :
    dist (a.P.book Z (a.w.x l)) (a.P.book Z (a.w.y l h)) ^ 2 ≤ 4 * len a.C Z := by
  let x := a.P.book Z (a.w.x l)
  let y := a.P.book Z (a.w.y l h)
  change dist x y ^ 2 ≤ _
  have hx : dist x 0 ^ 2 = _ := a.norm_x Z l
  have hy : dist y 0 ^ 2 = _ := a.norm_y Z l h
  have ht := dist_triangle x 0 y
  rw [dist_comm 0 y] at ht
  linear_combination pow_le_pow_left₀ dist_nonneg ht 2 + 2*hx + 2*hy +
    sq_nonneg (dist x 0 - dist y 0)

def bad (j i) := rk ((a.pkt.edge j i).split.part (dull a.m (a.pkt.low j) (a.pkt.high i)))

theorem response (j i) :
    dist (a.lowInk j i) (a.red j i) ^ 2 ≤ 4*p.ε^2 + 4*a.bad j i := by
  let E := a.pkt.edge j i
  let X := a.inputs j ∘ @Prod.fst _ (a.pkt.high i).idx
  let Y := a.flipped j i
  let d := dull a.m (a.pkt.low j) (a.pkt.high i)
  let w := fun e => len a.C (E.split.block e).obj
  have eq := a.P.evalSpec.mix_dist_add E.split X (fun _ => 0) Y (fun _ => 0)
  simp only [a.mix_zero, Book.map_zero, coneAdd_zero] at eq
  have hs : ∑ e, w e ≤ 4 := by
    have h : |(∑ e, w e)-1| ≤ p.err := a.bulk (a.edge_fine j i)
    linarith only [(abs_le.mp h).2, show p.err ≤ 1 by tropical [p.large]]
  calc
    _ ≤ dist (a.P.mix E.split X) (a.P.mix E.split Y) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg (shade_dist ..) _
    _ ≤ ∑ e, (p.ε ^ 2 * w e + 4 * d.indicator w e) := by
      rw [eq]
      refine Finset.sum_le_sum fun e _ => ?_
      by_cases h : e ∈ d
      · rw [Set.indicator_of_mem h]
        exact (a.price ..).trans (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) ((len a.C).nonneg _)))
      · rw [Set.indicator_of_notMem h, mul_zero, add_zero]
        exact (a.checks _).quiet _ _ (not_not.mp h)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, a.part_length, mul_comm 4 (p.ε^2)]
      exact add_le_add (mul_le_mul_of_nonneg_left hs (sq_nonneg _)) le_rfl

omit [Panel.EvalAPI] in
private theorem local_flash (Z : a.C) (l h) (hf : 0 < len a.C Z → a.m.flash l h) :
    dist (coneAdd (a.P.book Z (a.w.y l h)) (a.P.book Z a.w.u)) 0 ^ 2 ≤ p.ε ^ 2 * len a.C Z := by
  rcases ((len a.C).nonneg Z).eq_or_lt with hz | hz
  · have hy := a.norm_y Z l h
    have hu := a.norm_square (z := a.w.u) Z
    rw [← hz, sq_eq_zero_iff, dist_eq_zero] at hy
    rw [← hz, zero_mul, sq_eq_zero_iff, dist_eq_zero] at hu
    simp [hy, hu, ← hz]
  · exact (a.checks Z).flash _ _ (hf hz)

private theorem spike (i) :
    dist (coneAdd
      (selectMix a.P (a.pkt.edge i i).split (a.pkt.test i) (a.flipped i i))
      (selectMix a.P (a.pkt.edge i i).split (a.pkt.test i) (fun _ => a.w.u))) 0 ^ 2 ≤
      p.ε ^ 2 * (2 / p.M) := by
  let E := a.pkt.edge i i
  let s := a.pkt.test i
  have z : selectMix a.P E.split s (fun _ => 0) = 0 := by
    rw [selectMix, a.mix_zero, crop_zero]
  have eq := local_add a.P E.split s (a.flipped i i) (fun _ => a.w.u) (fun _ => 0) (fun _ => 0)
  simp only [z, Book.map_zero, coneAdd_zero, roll, tsum_fintype] at eq
  rw [eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (a.pkt.test_size i) (sq_nonneg _))
  rw [← a.part_length, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases h : e ∈ s
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    exact a.local_flash _ _ _ (a.pkt.flash i e h)
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]

theorem opposition (i) :
    dist (coneAdd (a.test i (a.red i i)) (a.test i (a.auxInk i i))) 0 ≤ 32 * p.ε / √p.M := by
  have c : a.P.Calm (a.flipped i i) 1 := by
    refine ⟨by norm_num, fun e => ?_⟩
    rw [a.P.amp_le_iff, flipped, Play.y, BookPoint.energy_comap, a.stage.rate_eq, a.ready.ex]
    norm_num
  have core := le_sqrt_of_sq_le (a.spike i)
  have d : dist (coneAdd
      (selectMix a.P (a.pkt.edge i i).split (a.pkt.test i) (a.flipped i i))
      (selectMix a.P (a.pkt.edge i i).split (a.pkt.test i) (fun _ => a.w.u)))
      (coneAdd (a.test i (a.red i i)) (a.test i (a.auxInk i i))) ≤ p.e 10 + p.e 10 :=
    (dist_coneAdd_le ..).trans (add_le_add
      ((crop_dist ..).trans (a.clipped _ _ c))
      ((crop_dist ..).trans (a.clipped _ _ ⟨by norm_num, fun _ => a.amp_u⟩)))
  refine (dist_triangle ..).trans ((add_le_add ((dist_comm ..).le.trans d) core).trans ?_)
  tropical [p.large, p.eps, p.m, p.cap]

end Arena
end

/-! # High reflection interface -/

section
open Real WeightMonodromy.LT.Corner
open scoped Ac

namespace Arena
variable {p : Scale} (a : Arena p)

/-- Root rotation, with action on the split edge rows. -/
structure Axis (i : Fin p.N) where
  turn : a.F → a.F
  edgeMap (j) : a.Leaf j i → a.Leaf j i
  band x : Band p.b (turn x)
  contract x y : dist (turn x) (turn y) ≤ dist x y
  origin : dist (turn 0) 0 ≤ p.e 800
  twice {x} : Band p.b x → dist (turn (turn x)) x ≤ p.e 800
  fee (j x) : cost p.b (a.lo j) (turn x) ≤ cost p.b (a.lo j) x + p.e 600
  rep {j x u e} : Matches p.b (a.edge j i) x u e →
    Matches p.b (a.edge j i) (turn x) (edgeMap j u) (e + p.e 800)
  red j : edgeMap j (a.lowInk j i) = a.red j i
  zero j : edgeMap j 0 = 0
  iso {u v} (hu : Band p.b u) (hv : Band p.b v) :
    dist (a.test i (edgeMap i u)) (a.test i (edgeMap i v)) =
      dist (a.test i u) (a.test i v)

end Arena
end
