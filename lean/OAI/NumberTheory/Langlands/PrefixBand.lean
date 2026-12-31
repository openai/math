module

public import OAI.NumberTheory.Langlands.Panel.EvalMix
public import OAI.NumberTheory.Langlands.GradeScore
import OAI.NumberTheory.Langlands.CAT0Sector
import OAI.NumberTheory.Langlands.SplitBuild
import OAI.NumberTheory.Langlands.MixOps
import OAI.NumberTheory.Langlands.RankMono.RankMonoScoreSpace

/-!
# Grade by a staircase band approximation
-/

noncomputable section
namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace Split

variable {D : Ac} [Abel D] [Measured D] [LengthComplete D]
variable {X : D} {κ : Type*} [Fintype κ] [LinearOrder κ]

public abbrev facet (S : Split X κ) :=
  S.grading.rankMono.mapScore2

public theorem facet_lipschitz (S : Split X κ) (x y) :
    dist (S.facet x) (S.facet y) ≤ dist x y :=
  (S.grading.rankMono.dist_le ..).trans (by simp)

public theorem facet_pair (S : Split X κ) (x y) :
    pairing x y ≤ pairing (S.facet x) (S.facet y) := by
  simpa [Score2.pairing_eq] using S.grading.rankMono.pair_le x.l2 y.l2

public theorem facet_self (S : Split X κ) (x) :
    pairing (S.facet x) (S.facet x) = pairing x x := by
  rw [Score2.pairing_eq, Score2.pairing_eq]
  simpa using S.grading.rankMono.pair_self x.toScore

public theorem facet_radius (S : Split X κ) (x) :
    dist (S.facet x) 0 = dist x 0 := by
  simpa [pairing_self, sq_eq_sq_iff_abs_eq_abs] using S.facet_self x

variable (S : Split X κ)

section
omit [LinearOrder κ]

public def facetAxis (c : κ → ℝ) : Score2 (Sb X) :=
  S.mixScore fun i => .constant (c i)

private theorem facetAxis_ge (c) (t) :
    (S.facetAxis c).ge t = S.part {i | t ≤ c i} := by
  rw [facetAxis, ge_mixScore]
  refine (S.stable_mix _).eq_of_block (S.stable_part _) fun i => ?_
  rw [mix_inf_block, Score2.toScore_constant, Score.ge_constant, block, ← part_inter]
  split
  · rw [Set.inter_eq_self_of_subset_right, top_inf_eq]
    exact Set.singleton_subset_iff.mpr (by assumption)
  · rw [Set.inter_singleton_eq_empty.mpr, part_empty, bot_inf_eq]
    exact ‹¬ t ≤ c i›

private theorem stable_axis (c) : S.StableScore (S.facetAxis c) :=
  S.stable_mixScore _

private theorem cancel_axis {x} (h : S.StableScore x) (c) :
    coneAdd (coneAdd x (S.facetAxis c)) (S.facetAxis (-c)) = x := by
  have h₁ := S.stable_axis c
  have h₂ := S.stable_axis (-c)
  rw [Score2.coneAdd_eq, Score2.coneAdd_eq]
  refine ((h.add h₁).add h₂).ext h (fun i => ?_)
  rw [(h.add h₁).loc_add h₂, h.loc_add h₁]
  simp only [facetAxis, loc_mixScore, loc_constant, Pi.neg_apply]
  apply Score2.toScore_injective
  simp [← Score.addConst_eq_add, Score.addConst_addConst]

end

variable {c : κ → ℝ}

public theorem facet_add_axis (hc : Antitone c) (x) :
    S.facet (coneAdd x (S.facetAxis c)) = coneAdd (S.facet x) (S.facetAxis c) := by
  rw [Score2.coneAdd_eq, facet, RankMono.mapScore2_add,
    (S.stable_axis _).grade, ← Score2.coneAdd_eq]
  intro t s
  rw [facetAxis_ge, inf_comm]
  conv_rhs => rw [inf_comm]
  refine S.grading.grSub_inf (fun i => ?_) _
  rw [cut_grading, dom_cut]
  by_cases h : s ≤ c i
  · exact .inr (S.part_mono fun j hj => h.trans (hc hj))
  · left; exact S.part_mono fun j hj => le_of_not_gt fun hg => h (hj.trans (hc hg.le))

public theorem facet_pair_axis (hc : Antitone c) (x) :
    pairing (S.facetAxis c) (S.facet x) = pairing (S.facetAxis c) x := by
  have h := S.facet_self (coneAdd x (S.facetAxis c))
  rw [S.facet_add_axis hc, pairing_coneAdd_self, pairing_coneAdd_self, facet_self] at h
  rw [pairing_comm, pairing_comm _ x]; linarith

public theorem facet_land (hc : Antitone c) (x) {y}
    (h : S.StableScore y) :
    dist (S.facet x) y ≤ dist (coneAdd x (S.facetAxis c)) (coneAdd y (S.facetAxis c)) := by
  apply le_trans _ (S.facet_lipschitz ..)
  rw [S.facet_add_axis hc, S.facet_add_axis hc, show S.facet y = y from h.grade]
  have hx : S.StableScore (S.facet x) := S.grading.stableScore x
  simpa only [S.cancel_axis hx, S.cancel_axis h, dist_self, add_zero] using
    dist_coneAdd_le (coneAdd (S.facet x) (S.facetAxis c)) (S.facetAxis (-c))
      (coneAdd y (S.facetAxis c)) (S.facetAxis (-c))

end Split

section
variable {D : Ac} [Abel D] [Measured D] [LengthComplete D]
variable {κ : Type*} [Fintype κ] [LinearOrder κ] {η A : ℝ}

public theorem Panel.grade_taper {V W : D} (G : Grading V W κ)
    {f} (h : Score2.Taper (L := Sb V) f η A) : (G.rankMono.mapScore2 f).Taper η A := by
  constructor
  · rw [← G.rankMono.mapScore2_zero]
    exact (G.rankMono.dist_le _ _).trans (by simpa using h.norm)
  · have hc : G.rankMono.mapScore2 (f.cap (A/η)) = (G.rankMono.mapScore2 f).cap (A/η) := by
      refine Score2.ext (funext fun t => ?_)
      rw [Score2.ge_cap, G.ge_mapScore2, G.ge_mapScore2, Score2.ge_cap]
      split_ifs <;> simp
    rw [← hc]
    exact (G.rankMono.dist_le _ _).trans (by simpa using h.tail)

end

namespace Panel

variable {C D : Ac.{0}} [Abel C] [Measured C] [Abel D] [Measured D] [LengthComplete D]
variable {Ω ι : Type} (P : Panel Ω C D) {X Y : C}
variable {σ : ι → Type} [∀ i, Fintype (σ i)]
variable (p : ∀ i, Page Ω (σ i))

@[expose] public def stairPoints (v : ∀ i, σ i → ℝ) : ι → BookPoint Ω :=
  fun i => (p i).point (v i)

/-- Prefix flags cut by page scores. -/
public structure StairBands (u : ∀ i, σ i → ℝ) (ε : ℝ) where
  n : ℕ
  c : Fin (n+1) → ℝ
  anti : Antitone c
  bands {X : C} : Split X ι → Split (P.J X) (Fin (n+1))
  maps {X Y : C} {S : Split X ι} {T : Split Y ι} {R : RelA X Y} (h : R.Blockwise S T) :
    (P.J.relMap R).Blockwise (bands S) (bands T)
  stable {X : C} (S : Split X ι) (y) : (bands S).StableScore (P.mix S (stairPoints p y))
  approx {X : C} (S : Split X ι) (h : Real.sqrt (len C X) ≤ 5) :
    dist (P.mix S (stairPoints p u)) ((bands S).facetAxis c) ≤ ε

variable {P p} {u : ∀ i, σ i → ℝ} {n : ℕ} {c : Fin (n+1) → ℝ} {r : ℝ}
variable (b : ∀ i, Bands P (p i) (u i) c r)

private def atBand (s : Set (Fin (n+1))) (i : ι) : AT P.J P.J where
  app X := ((b i).split X).proj s
  natural f := (b i).natural f s

variable [Fintype ι] (S : Split X ι)

private def pasted : Split (P.J X) (Fin (n+1)) :=
  (P.J.splitMap S).mixSplit (fun i => (b i).split X) (fun i s => (atBand b s i).blockwise S)

private theorem pastedMaps {S : Split X ι} {T : Split Y ι} {R : RelA X Y}
    (h : R.Blockwise S T) :
    (P.J.relMap R).Blockwise (pasted b S) (pasted b T) :=
  fun s => AT.mix_maps h (atBand b s)

set_option backward.isDefEq.respectTransparency.types false in
private theorem pastedAxis :
    (pasted b S).facetAxis c = (P.J.splitMap S).mixScore (fun i => (b i).v X) := by
  refine Score2.ext (funext fun t => ?_)
  simp_rw [Split.facetAxis_ge, pasted, Split.part_mixSplit, Split.ge_mixScore, Bands.ge_v]

variable [BookAPI]

private theorem pastedStable (y) :
    (pasted b S).StableScore (P.mix S (stairPoints p y)) := by
  intro t
  rw [mixLaw_cut, mixedCut]
  intro s _ hx
  change AT.mix S (atBand b s) _ ∈ _
  rw [Split.mem_mix] at hx ⊢
  intro i
  rw [← (AT.mix_blockwise _ _).apply, AT.mix_apply _ _ i ⟨_,rfl⟩]
  exact (b i).stable _ _ _ s (hx i)

private theorem pastedApprox {ε : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (hcard : Fintype.card ι * (5 * r) ^ 2 ≤ ε ^ 2)
    (h : Real.sqrt (len C X) ≤ 5) :
    dist (P.mix S (stairPoints p u)) ((pasted b S).facetAxis c) ≤ ε := by
  have hm : P.mix S (stairPoints p u) = (P.J.splitMap S).mixScore
      (fun i => P.book X (stairPoints p u i)) := by
    refine Score2.ext (funext fun t => ?_)
    simp_rw [mixLaw_cut, Split.ge_mixScore, ge_book, mixedCut]
  apply le_of_sq_le_sq _ hε.le
  rw [hm, pastedAxis, Split.dist_sq_mixScore]
  apply le_trans _ hcard
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg
    (((P.J.splitMap S).dist_loc_le ..).trans (((b i).approx X).trans
      (mul_le_mul_of_nonneg_right h hr.le))) _

public theorem stairBands [SplitAPI] (P : Panel Ω C D) (p : ∀ i, Page Ω (σ i))
    (u) {ε : ℝ} (hε : 0 < ε) : Nonempty (P.StairBands p u ε) := by
  let k : ℝ := Fintype.card ι
  have hk : 0 ≤ k := by unfold k; positivity
  let r := ε / (k+1) / 5
  have hr : 0 < r := by unfold r; positivity
  have hc : k * (5*r)^2 ≤ ε^2 := by
    calc
      _ ≤ (k+1)^2 * (5*r)^2 := by gcongr; nlinarith
      _ = ε^2 := by unfold r; field_simp
  obtain ⟨B,hB⟩ := (Set.finite_range fun i => P.rate * (p i).dot (u i) (u i)).bddAbove
  obtain ⟨n,c,hc',bands⟩ := SplitAPI.bands B hr
  let b := fun i => (bands P (p i) (u i) (hB (Set.mem_range_self i))).some
  exact ⟨⟨n, c, hc'.antitone, pasted b, pastedMaps b, fun S => pastedStable b S,
    fun S => pastedApprox b S hε hr hc⟩⟩

end Panel
end OAI.NumberTheory.Langlands
