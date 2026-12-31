module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Drill.Grown
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Drill.Prices

import OAI.NumberTheory.Langlands.Layout.CarveSup
import OAI.NumberTheory.Langlands.SplitFinite
import OAI.NumberTheory.Langlands.Length.SbDist

/-!
# Age and cell compatibility

Use edge parts from the square, which are compatible with low layout
blocks directly. Compare joins with the desired object along

  object ≥ point-reading ≤ high vertices ≥ edges.

For ages the rank bounds of detection give each comparison.
For cell sums, bound the sum with the complementary comparisons;
the target objects split, and the high vertex groups are nearly
complementary by balance.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Drill

open Restr Incidence

private theorem zigzag {C : Ac} [Abel C] (ℓ : Length C ℝ) {X : C}
    {A P U T : Sb X} (h₁ : P ≤ A) (h₂ : P ≤ U) (h₃ : T ≤ U) :
    ℓ.sbDist T A ≤ ℓ.sb U - ℓ.sb T + (ℓ.sb U - ℓ.sb P) + (ℓ.sb A - ℓ.sb P) := by
  apply (ℓ.sbDist_triangle _ P _).trans
  rw [ℓ.sbDist_of_le h₁]
  apply add_le_add (le_trans (ℓ.sbDist_triangle _ U _) ?_) le_rfl
  rw [ℓ.sbDist_of_le h₃, ℓ.sbDist_comm, ℓ.sbDist_of_le h₂]

variable (d : Drill)

abbrev License (g) (L : Layout d.X (Label d.h₀ g)) : Prop :=
  Basin d.r d.D d.v d.z.x d.T d.M d.h₀ d.h g L

private def stage {g} (E : (d.low g).Vert → d.high.Vert → Sb d.X)
    (s : ℝ) (J : Finset d.high.Vert) : Sb d.X :=
  J.sup fun j => Finset.univ.sup fun i => E i j ⊓ d.growing s j

abbrev cells (u : Set d.ι) : Sb d.X :=
  d.p.cells d.z d.Q d.P d.a d.b u

variable {d} (hd : d.Valid) {g : d.K₀.G}
variable {E : (d.low g).Vert → d.high.Vert → Sb d.X} (hg : d.Grown g E)
variable {L} (hL : d.License g L)

private theorem stage_le (s) (J) :
    d.stage E s J ≤ J.sup (d.growing s) :=
  Finset.sup_le (fun _ hj => Finset.sup_le
    (fun _ _ => inf_le_right.trans (Finset.le_sup hj)))

include hg hL in
private theorem stage_carves (s) (J) :
    L.Carves d.ℓ (d.stage E s J) (L.defect d.ℓ) := by
  rw [stage, Finset.sup_comm]
  refine L.carves_sup d.ℓ _ _ (d.lowEquiv g) (fun i _ => ?_)
  apply le_trans _ (hL.represents.le _)
  rw [← d.V_eq]
  exact Finset.sup_le (fun j _ => inf_le_left.trans (hg.le_left i j))

namespace Valid

include hd

include hL in
theorem license_defect : L.defect d.ℓ ≤ d.purse :=
  hL.defect.trans_eq (by rw [hd.ok.width]; rfl)

include hL in
theorem carve_age {s} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    L.Carves d.ℓ (d.age s) (d.H / d.T) := by
  obtain ⟨E, hg⟩ := hd.grown g
  let J := Finset.univ (α := d.high.Vert)
  apply ((stage_carves hg hL s J).near (zigzag d.ℓ (hd.joint_le_age hs)
    (hd.joint_le_growing hs.1) (stage_le s J))).mono
  have h₁ : _ ≤ d.ℓ.sb (d.stage E s J) := hg.stage_min hs
  linarith only [hg.stage_max hs, h₁, hd.len_joint hs, hd.len_age hs,
    hd.license_defect hL, hd.δ_le, hd.error_purse, hd.purse_nonneg, hd.purse_small]

open Classical

omit hd in
private def routeCells (d : Drill) (u : Set d.ι) : Finset d.high.Vert :=
  Finset.univ.filter (fun j => j.1 ∈ u)

omit hd in
private def points (d : Drill) (u : Set d.ι) : Sb d.X :=
  (Finset.univ.filter (fun i : d.Q.Vert => i.1 ∈ u)).sup d.point

variable (u : Set d.ι)

private theorem points_le : points d u ≤ d.cells u := by
  refine Finset.sup_le (fun i hi => (hd.packs.slot_le i).trans ?_)
  exact Finset.le_sup (f := d.p.piece d.z d.Q d.P d.a d.b)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)

private theorem points_le_high : points d u ≤ (routeCells d u).sup d.U := by
  refine Finset.sup_le (fun i hi => (hd.point_le_U i).trans ?_)
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)

private theorem cells_total :
    d.ℓ.sb (d.cells u) + d.ℓ.sb (d.cells uᶜ) = d.H := by
  obtain ⟨S, hS⟩ := hd.packs.exists_pieceSplit
  have he (u : Set d.ι) : d.cells u = S.part (Prod.fst ⁻¹' u) := by
    let s := Finset.univ.filter (fun i : d.Q.Piece d.P => i.1 ∈ u)
    have : (↑s : Set (d.Q.Piece d.P)) = Prod.fst ⁻¹' u := by ext; simp [s]
    rw [← this, S.part_finset, show S.block = _ from funext hS]
    rfl
  rw [he, he, Set.preimage_compl, ← d.ℓ.modular]
  have hc := S.compl_part (Prod.fst ⁻¹' u)
  rw [hc.sup_eq_top, hc.inf_eq_bot, Length.sb_bot, add_zero, Length.sb_top]
  exact hd.len_X

private theorem points_total :
    d.H - d.δ ≤ d.ℓ.sb (points d u) + d.ℓ.sb (points d uᶜ) := by
  have h := hd.len_joint (s := 1) ⟨zero_le_one, le_rfl⟩
  rw [one_mul, d.joint_one] at h
  apply h.trans
  refine le_trans (d.ℓ.sb_mono ?_) (d.ℓ.sb_sup_le ..)
  apply Finset.sup_le
  intro i hi
  have h (w : Set d.ι) (hm : i.1 ∈ w) : d.point i ≤ points d w :=
    Finset.le_sup (Finset.mem_filter.mpr ⟨hi, hm⟩)
  by_cases hm : i.1 ∈ u
  · exact le_sup_of_le_left (h u hm)
  · exact le_sup_of_le_right (h uᶜ hm)

omit hd in
private theorem route_compl :
    routeCells d uᶜ = (routeCells d u)ᶜ := by
  ext; simp [routeCells]

include hg

private theorem high_total :
    d.ℓ.sb ((routeCells d u).sup d.U) + d.ℓ.sb ((routeCells d uᶜ).sup d.U) ≤
      d.H + 3 * d.error := by
  rw [route_compl]
  have h := (abs_le.mp hg.right.total).2
  rw [Length.sb_top, hd.len_X] at h
  linarith only [(abs_le.mp (hg.right.error (routeCells d u))).2,
    (abs_le.mp (hg.right.error (routeCells d u)ᶜ)).2, h,
    Finset.sum_add_sum_compl (routeCells d u) d.heights]

omit hd in
private theorem stage_total :
    d.H - d.error ≤
      d.ℓ.sb (d.stage E 1 (routeCells d u)) + d.ℓ.sb (d.stage E 1 (routeCells d uᶜ)) := by
  have h : d.H - d.error ≤ d.ℓ.sb (d.stage E 1 Finset.univ) := by
    simpa only [one_mul, stage] using hg.stage_min (s := 1) ⟨zero_le_one, le_rfl⟩
  apply h.trans
  refine le_trans (d.ℓ.sb_mono ?_) (d.ℓ.sb_sup_le ..)
  rw [route_compl]
  unfold stage
  rw [← Finset.sup_union]
  simp

private theorem cells_dist :
    d.ℓ.sbDist (d.stage E 1 (routeCells d u)) (d.cells u) ≤ 9 * d.error := by
  have he (u : Set d.ι) := zigzag d.ℓ (hd.points_le u) (hd.points_le_high u)
    (show d.stage E 1 (routeCells d u) ≤ _ by
      simpa only [growing_one] using (stage_le (E := E) 1 (routeCells d u)))
  linarith only [he u, he uᶜ, d.ℓ.sbDist_nonneg (d.stage E 1 (routeCells d uᶜ)) (d.cells uᶜ),
    hd.high_total hg u, stage_total hg u, hd.cells_total u, hd.points_total u, hd.δ_le]

omit hg
include hL

theorem carve_cells : L.Carves d.ℓ (d.cells u) (d.H / d.T) := by
  obtain ⟨E, hg⟩ := hd.grown g
  apply ((stage_carves hg hL 1 _).near (hd.cells_dist hg u)).mono
  linarith only [hd.license_defect hL, hd.error_purse, hd.purse_nonneg, hd.purse_small]

end Valid

end OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Drill
