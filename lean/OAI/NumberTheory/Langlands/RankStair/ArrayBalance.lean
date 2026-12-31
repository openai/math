module

public import OAI.NumberTheory.Langlands.Sq.ArraySlice
public import OAI.NumberTheory.Langlands.RankedBalance
import OAI.NumberTheory.Langlands.RankHom.NormalizedMap
import OAI.NumberTheory.Langlands.ProjectionSlice
public import OAI.NumberTheory.Langlands.ArrayLens.ArrayProjection

/-!
# Grading and centering along an auxiliary staircase
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

namespace RankStair

open Combinatorics.Langlands

open Score

variable {C : Ac} [Abel C] {E : C} {n : ℕ} (c : RankStair n (Sb E))

def Cell (i : Fin n) : C := Sq.piece (c i.castSucc) (c i.succ)

def cellSq (i : Fin n) : Sq E (c.Cell i) := Sq.interval _ _

@[simp] theorem cell_lo (i) : (c.cellSq i).lo = c i.castSucc := Sq.interval_lo (c.step i)

@[simp] theorem cell_hi (i) : (c.cellSq i).hi = c i.succ := Sq.interval_hi ..

abbrev SplitAux := bipro c.Cell

variable [Measured C] [LengthComplete C]

theorem lenSplit : len C c.SplitAux = len C E := by
  have e (i) : len C (c.Cell i) = rk (c i.succ) - rk (c i.castSucc) := by
    simpa using (c.cellSq i).len_eq
  rw [Length.apply_bipro, Finset.sum_congr rfl (fun i _ => e i),
    sum_step (fun j => rk (c j)), c.first, c.last, rk_bot, sub_zero, Sb.rk_top]

def diagonal (I : Type*) [Finite I] : RankStair n (Sb (copies I E)) where
  toFun i := copies.rankHom I E (c i)
  monotone := (copies.rankHom I E).monotone.comp c.monotone
  first := by rw [c.first, map_bot]
  last := by rw [c.last, map_top]

variable (I : Type*) [Finite I]

def boxAt (i : Fin n) : RankHom (RankIcc ((c.diagonal I).step i))
    (Sb (copies I (c.Cell i))) :=
  ((c.cellSq i).copiesSq I).cutRankHom _ (by rw [Sq.copiesSq_lo, cell_lo]; rfl)
    (by rw [Sq.copiesSq_hi, cell_hi]; rfl)

def box : RankHom (c.diagonal I).Gr (∀ i, Sb (copies I (c.Cell i))) where
  toFun x i := c.boxAt I i (x i)
  map_sup' _ _ := funext fun i => map_sup (c.boxAt I i).toBoundedLatticeHom _ _
  map_inf' _ _ := funext fun i => map_inf (c.boxAt I i).toBoundedLatticeHom _ _
  map_top' := funext fun i => map_top (c.boxAt I i).toBoundedLatticeHom
  map_bot' := funext fun i => map_bot (c.boxAt I i).toBoundedLatticeHom
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' x := by
    rw [rk_pi, rk_pi, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => (c.boxAt I i).rk_apply _)

def pour : RankHom (c.diagonal I).Gr (Sb (copies I c.SplitAux)) :=
  (copies.mix I c.Cell).rankHom.comp ((Sb.prodPiHom _).comp (c.box I))

@[simp] theorem pour_scale : (c.pour I).scale = 1 := by simp [pour, box]

variable {c I} {t : Fin n → ℝ} {P : Score (Sb E)} {δ : ℝ}

theorem Bins.diag (h : c.Bins t δ P) (I : Type*) [Finite I] :
    (c.diagonal I).Bins t δ (P.diag I) where
  level i := by
    obtain ⟨s,e⟩ := h.level i
    exact ⟨s, congrArg (copies.rankHom I E) e⟩
  bottom i := congrArg (copies.rankHom I E) (h.bottom i)
  top i := congrArg (copies.rankHom I E) (h.top i)

variable (c t) {J : Type*} [Finite J] {F G : Score (Sb (copies I E))}

def rinse (F : Score (Sb (copies I E))) : Score (Sb (copies I c.SplitAux)) :=
  (c.pour I).mapScore ((c.diagonal I).balance t F)

theorem rinse_mix (F : Score (Sb (copies I E))) :
    c.rinse t F =
      mix fun i => (((c.cellSq i).copiesSq I).pushScore F).addConst (-t i) := by
  have e : (c.box I).mapScore ((c.diagonal I).balance t F) =
      Score.pi (fun i => (((c.cellSq i).copiesSq I).pushScore F).addConst (-t i)) := by
    refine Score.coord_ext fun i => ?_
    rw [coord_pi]
    change (c.boxAt I i).mapScore ((F.slice _).addConst (-t i)) = _
    rw [RankHom.mapScore_addConst, boxAt, Sq.cutRankHom_slice]
  exact congrArg (fun X => (copies.mix I c.Cell).rankHom.mapScore
    ((Sb.prodPiHom _).mapScore X)) e

theorem rinse_act [QLinear C] (g : MatIso I J) :
    c.rinse t (g.act F) = g.act (c.rinse t F) := by
  rw [rinse_mix, rinse_mix, MatIso.act_mix]
  simp [Sq.pushScore_act]
  simp [MatIso.act]

theorem rinse_flag (p : ArrayLens I J) :
    c.rinse t (p.flag F) = p.flag (c.rinse t F) := by
  simp only [rinse_mix, Sq.pushScore_flag]
  simp only [ArrayLens.flag, tile_mix]
  simp [tile]

theorem bounded_rinse (hf : F.Bounded) : (c.rinse t F).Bounded :=
  ((c.diagonal I).bounded_balance t hf).mapScore _

theorem nd2_rinse (hf : F.L2) (hg : G.L2) :
    (c.rinse t F).nd2 (c.rinse t G) ≤ F.nd2 G := by
  rw [rinse, rinse, RankHom.nd2_mapScore _ (by simp)]
  exact nd2_balance _ _ hf hg

theorem mean_rinse (hf : F.L2) (hg : G.L2) :
    (c.rinse t F).nmean - (c.rinse t G).nmean = F.nmean - G.nmean := by
  rw [rinse, rinse, RankHom.nmean_mapScore _ (by simp),
    RankHom.nmean_mapScore _ (by simp), nmean_balance_sub _ _ hf hg]

namespace Bins

variable {c t} (h : c.Bins t δ P)
include h

theorem residual_rinse (I : Type*) [Finite I] :
    (c.rinse t (P.diag I)).InRange 0 δ :=
  (h.diag I).residual.mapScore _

theorem nd2_rinse_diag (F : Score (Sb (copies I E))) :
    (c.rinse t (P.diag I)).nd2 (c.rinse t F) = (P.diag I).nd2 F := by
  rw [rinse, rinse, RankHom.nd2_mapScore _ (by simp),
    nd2_balance_eq _ _ (compatible_of_ge (h.diag I).level)]

theorem nd1_rinse_diag (F : Score (Sb (copies I E))) :
    (c.rinse t (P.diag I)).nd1 (c.rinse t F) = (P.diag I).nd1 F := by
  rw [rinse, rinse, RankHom.nd1_mapScore _ (by simp),
    nd1_balance_eq _ _ (compatible_of_ge (h.diag I).level)]

open ArrayLens

theorem pair_rinse_le [QLinear C] {H : Type*} [Group H]
    {φ : H →* MatIso I I}
    (hp : Projects φ F (P.diag I)) (hg : G.L2) (hz : Frozen φ G) :
    (c.rinse t F).npair (c.rinse t G) ≤
      (c.rinse t (P.diag I)).npair (c.rinse t G) := by
  rw [rinse, rinse, rinse, RankHom.npair_mapScore _ (by simp),
    RankHom.npair_mapScore _ (by simp)]
  refine pair_balance_le _ _ hp.source hp.l2 hg fun i => ?_
  exact hp.slice_projection _ ((h.diag I).level _) ((h.diag I).level _) hg hz

end OAI.NumberTheory.Langlands.RankStair.Bins
