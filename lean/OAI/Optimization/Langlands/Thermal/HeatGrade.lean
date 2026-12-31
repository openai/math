module

import OAI.NumberTheory.Langlands.Score.ScoreAffine
public import OAI.Optimization.Langlands.Thermal.Legs.HeatMesh
public import OAI.NumberTheory.Langlands.IndepPair.PiTensor
public import OAI.NumberTheory.Langlands.ScoreTensorSlice
import OAI.NumberTheory.Langlands.PiScoreSpace
import OAI.NumberTheory.Langlands.ScoreTensorGrid

/-!
# Grading legs by a mesh

Slice by each cell, translate its scores by minus the mesh node, and
scale all masses for normalization. The new legs have the property that
all cells are balanced simultaneously.

Slicing can only decrease total heat. Grading commutes with tensoring
on the right.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace OAI.Optimization.Langlands.Thermal

open NumberTheory.Langlands

variable {C : Climate} {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable {n : ℕ}

theorem mono_slice {x y : L} (e : x ≤ y) {X Y : Score L} (h : X ≤ Y) :
    X.slice e ≤ Y.slice e := fun t => RankIcc.cut_mono _ (h t)

theorem bounded_slice {x y : L} (e : x ≤ y) {X : Score L} (h : X.Bounded) :
    (X.slice e).Bounded := by
  have flat (a) : (Score.constant a).slice e = Score.constant a := by
    ext t
    simp only [Score.ge_slice, Score.ge_constant]
    split <;> simp [e]
  obtain ⟨b, _, hl, hr⟩ := h.exists_inRange
  exact Score.InRange.bounded (a := -b) (b := b)
    ⟨by rw [← flat]; exact mono_slice e hl,
      by rw [← flat]; exact mono_slice e hr⟩

theorem bounded_pi {ι : Type*} {A : ι → Type*} [Finite ι]
    [∀ i, CompleteLattice (A i)] {X : ∀ i, Score (A i)} (h : ∀ i, (X i).Bounded) :
    (Score.pi X).Bounded := by
  choose b _ hb using fun i => (h i).exists_inRange
  obtain ⟨d, hd⟩ := (Set.finite_range b).bddAbove
  apply Score.InRange.bounded (a := -d) (b := d)
  rw [Score.inRange_pi]
  exact fun i => (hb i).mono (neg_le_neg (hd ⟨i, rfl⟩)) (hd ⟨i, rfl⟩)

namespace Legs

section Sum

variable {ι : Type*} {A : ι → Type*} [Fintype ι]
  [∀ i, CompleteLattice (A i)] [∀ i, Ranked (A i)] [∀ i, CutOK (A i)]
  (F : ∀ i, Legs C (A i))

def pi : Legs C (∀ i, A i) where
  X l := Score.pi (fun i => (F i).X l)
  bounded l := bounded_pi fun i => (F i).bounded l

set_option backward.isDefEq.respectTransparency.types false in
theorem μ_pi (l x) : (pi F).μ l x = ∑ i, (F i).μ l (x i) := by
  simp only [μ, mass]
  rw [Score.pair_eq_sum (dye_bounded ((pi F).bounded l) _).l2
    (Score.bounded_ind _).l2, Finset.mul_sum]
  simp only [pi, dye, Score.coord_map, Score.coord_pi, Score.coord_ind]

set_option backward.isDefEq.respectTransparency.types false in
theorem out_pi (x) : (pi F).out x = ∑ i, (F i).out (x i) := by
  simp only [out, μ_pi, Finset.expect_sum_comm]

set_option backward.isDefEq.respectTransparency.types false in
theorem price_pi (z x) : (pi F).price z x = ∑ i, (F i).price z (x i) := by
  simp only [price, μ_pi, out_pi, ← Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.sum_add_distrib, Pi.top_apply]

theorem wins_pi {z x} (h : ∀ i, (F i).Wins z (x i)) : (pi F).Wins z x := by
  intro y
  rw [price_pi, price_pi]
  exact Finset.sum_le_sum fun i _ => h i _

theorem low_pi (z) : (pi F).low z = ∑ i, (F i).low z := by
  choose x hx using fun i => (F i).exists_wins z
  rw [← (wins_pi F hx).price_eq, price_pi]
  exact Finset.sum_congr rfl fun i _ => (hx i).price_eq

set_option backward.isDefEq.respectTransparency.types false in
theorem heat_pi : (pi F).heat = ∑ i, (F i).heat := by
  simp only [heat, low_pi, integral_finsetSum _ (fun i _ => (F i).integrable_low)]

end Sum

variable (F : Legs C L) {x y : L}

def slice (e : x ≤ y) : Legs C (RankIcc e) where
  X l := (F.X l).slice e
  bounded l := bounded_slice _ (F.bounded l)

theorem μ_slice (e : x ≤ y) (l c) : (F.slice e).μ l c = F.μ l c.val - F.μ l x :=
  mass_slice (C.a_ne _) (F.bounded l) e c

theorem out_slice (e : x ≤ y) (c) : (F.slice e).out c = F.out c.val - F.out x := by
  simp only [out, μ_slice, Finset.expect_sub_distrib]

theorem price_slice (e : x ≤ y) (z c) :
    (F.slice e).price z c = F.price z c.val - F.price z x +
      Real.exp (-z / C.θ) * (F.out y - F.out x) := by
  simp only [price, μ_slice, out_slice, RankIcc.val_top]
  ring

theorem wins_slice (e : x ≤ y) {z} {c : RankIcc e}
    (h : F.Wins z c.val) : (F.slice e).Wins z c := by
  intro a
  rw [price_slice, price_slice]
  gcongr
  exact h _

set_option backward.isDefEq.respectTransparency.types false in
theorem slice_heat_le (u : FlagChain L n) :
    ∑ i, (F.slice (u.le i)).heat ≤ F.heat := by
  simp only [heat, ← integral_finsetSum _ (fun i _ => (F.slice (u.le i)).integrable_low)]
  apply integral_mono (integrable_finsetSum _ fun i _ => integrable_low _) F.integrable_low
  intro z
  refine le_ciInf fun a => ?_
  let v b := F.price z (a ⊓ b) + Real.exp (-z / C.θ) * F.out b
  have bd (i) : (F.slice (u.le i)).low z ≤ v (u.hi i) - v (u.lo i) := by
    refine (low_le _ z (RankIcc.cut _ a)).trans ?_
    rw [price_slice, RankIcc.val_cut]
    have h := F.price_sub z (a ⊓ u.hi i) (u.lo i)
    rw [inf_assoc, inf_eq_right.mpr (u.le i)] at h
    unfold v
    linear_combination h
  refine (Finset.sum_le_sum fun i _ => bd i).trans ?_
  rw [u.sum_sub v]
  simp [v]

section Grade

variable (u : FlagChain L n) (s : Fin (n+1) → ℝ) (q : ℝ)

def grade : Legs C (∀ i, u.Cell i) :=
  pi fun i => (F.slice (u.le i)).move (-s i.castSucc) q

def root : ℝ :=
  ∑ i : Fin n, Real.exp (s i.castSucc / C.r) *
      (F.μ none (u.hi i) - F.μ none (u.lo i))

theorem grade_μ : (F.grade u s q).μ none ⊤ = Real.exp q * F.root u s := by
  simp only [grade, μ_pi, move_μ, μ_slice, Pi.top_apply, RankIcc.val_top, Climate.a_none,
    neg_mul_neg, root, div_eq_inv_mul, mul_assoc, Finset.mul_sum]

theorem grade_heat : (F.grade u s q).heat ≤ Real.exp q * F.heat := by
  simp only [grade, heat_pi, move_heat, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (slice_heat_le ..) (Real.exp_pos _).le

theorem grade_coord (l i) :
    ((F.grade u s q).X l).coord i =
      ((F.X l).slice (u.le i)).addConst (-s i.castSucc + q / C.a l) := rfl

theorem grade_mono (G : Legs C L) (l) (h : F.X l ≤ G.X l) :
    (F.grade u s q).X l ≤ (G.grade u s q).X l := by
  rw [Score.le_iff_coord]
  intro i t
  simp only [grade_coord, Score.ge_addConst]
  exact mono_slice _ h _

variable {u s F} {w : ℝ}

theorem Mesh.grade_balanced (m : F.Mesh w u s) (hr : Real.exp q * F.root u s = 1)
    {Y : Score L} (hY : Y.Bounded) (h : ∀ i, F.X (some i) ≤ Y)
    (he : Real.exp q * (F.fuse hY).heat ≤ Real.exp (C.p + 1)) :
    (F.grade u s q).Balanced w where
  unit := (F.grade_μ ..).trans hr
  front := wins_pi _ fun i a => by
    rw [move_price, move_price, zero_sub, neg_neg]
    rw [Pi.bot_apply]
    exact mul_le_mul_of_nonneg_left
      (F.wins_slice (u.le i) (c := ⊥) (m.wins i.castSucc) a) (Real.exp_pos _).le
  back := wins_pi _ fun i a => by
    rw [move_price, move_price, show -w - -s i.castSucc = s i.succ by rw [m.step]; ring]
    rw [Pi.top_apply]
    exact mul_le_mul_of_nonneg_left
      (F.wins_slice (u.le i) (c := ⊤) (m.wins i.succ) a) (Real.exp_pos _).le
  cover := by
    let G := (F.fuse hY).grade u s q
    refine ⟨_, G.bounded (some 0), fun i => ?_, ?_⟩
    · exact F.grade_mono u s q (F.fuse hY) (some i) (h i)
    · have hh : (F.grade u s q).fuse (G.bounded (some 0)) = G := by
        apply Legs.ext
        funext l
        cases l <;> rfl
      rw [hh]
      exact ((F.fuse hY).grade_heat ..).trans he

end Grade

section Step

variable {M K : Type*}
variable [CompleteLattice M] [Ranked M] [CutOK M]
variable [CompleteLattice K] [Ranked K] [CutOK K]
variable (e : IndepPair L M K) (u : FlagChain L n)

def leftGrade : FlagChain K n :=
  u.map e.left (fun _ _ h => e.left_mono h) (map_bot _) (map_top _)

def leftPair : IndepPair (∀ i, u.Cell i) M (∀ i, (leftGrade e u).Cell i) :=
  .piLeft (fun i => e.sliceLeft (u.le i))

set_option backward.isDefEq.respectTransparency.types false in
theorem tensor_grade (s : Fin (n+1) → ℝ) (q : ℝ) (G : Legs C M) :
    (F.grade u s q).tensor (leftPair e u) G =
      (F.tensor e G).grade (leftGrade e u) s q := by
  apply Legs.ext; funext l; apply Score.coord_ext; intro i
  rw [grade_coord]
  simp only [tensor, leftPair, IndepPair.coord_tensor_piLeft, grade_coord]
  rw [IndepPair.tensor_addConst_left]
  exact congrArg (fun X => Score.addConst X _)
    (e.slice_tensor_left (F.X l) (G.X l) (u.le i)).symm

end Step

end Legs

end OAI.Optimization.Langlands.Thermal

