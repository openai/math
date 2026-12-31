module

public import OAI.Analysis.Langlands.Age.Insert
public import OAI.Analysis.Langlands.Age.PanelBudget
public import OAI.NumberTheory.Langlands.Reel.Grid
import OAI.Analysis.Langlands.Age.Tuned.TunedLie

/-!
# Focal criterion on wave measures for the reel budget
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Reel
open Analysis.Langlands.Age TimeGroup ArithmeticIntersections _root_.MeasureTheory Set

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  (C : Reel K)

/-- Near: equal finite label and small Lie-step insertion in compact blur. -/
def near (k : ℕ) := tagged (C.tr k) (C.record k)

theorem near_flows (k) : (C.near k).Flows :=
  tagged_flows _ _ (C.continuous_record k)

theorem outlier_subset (k) (L r : ℝ) :
    (C.near k).outlier L r ⊆
      C.blur k ⁻¹' (window _ L \ expBox r) ∪ {z ∈ window _ L | C.label k z.2 ≠ 1} := by
  rintro z ⟨w,bad⟩
  by_cases b : C.blur k z ∈ expBox r
  · right
    refine ⟨w,fun e => bad (fun x => ⟨?_,?_⟩)⟩
    · rw [map_mul]
      exact insert_right b _
    · simp [record,e]
  · left;exact ⟨w,b⟩

variable {C}
section

variable {D : Hub} {ι : Type} [Fintype ι] {n : ι → ℕ}
  {τ : ∀ i, C.Tint D (n i)} (h : ∀ i, (τ i).Arch)
include h


private theorem scene_lipschitz :
    ∃ L : ℝ, 0 < L ∧ ∀ k {r z y}, C.near k r z y → ∀ j,
      |C.scene τ k z j - C.scene τ k y j| ≤ L*r := by
  choose U m b using (fun i a j => ((h i).tuned_inv a j).exp_bound)
  obtain ⟨M,u⟩ := (finite_range
    (fun x : Σ i, Fin (n i) × Fin (n i) => U x.1 x.2.1 x.2.2)).bddAbove
  refine ⟨max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left ..), fun k r z y hn j => ?_⟩
  have hp := (C.near_flows k).pitch hn
  have rp := (abs_nonneg _).trans hp
  rcases j with (_|⟨⟨i,a,d⟩,t⟩)
  · rw [abs_sub_comm]
    exact hp.trans (le_mul_of_one_le_left rp (le_max_left ..))
  obtain ⟨x,v,j,hz,hy,-,X,n,ex⟩ := hn.1
  have dT : ‖(τ i).T (C.blur k z).2⁻¹ a d - (τ i).T (C.blur k y).2⁻¹ a d‖ ≤ max 1 M * r := by
    rw [← dist_eq_norm_sub,dist_comm,blur,hz,hy]
    simp only [Prod.snd_mul, ← ex]
    exact (b i a d _ _ X).trans (mul_le_mul
      ((u (mem_range_self ⟨i,a,d⟩)).trans (le_max_right ..)) n (norm_nonneg _)
      (le_trans zero_le_one (le_max_left ..)))
  cases t
  · exact (Complex.abs_re_le_norm _).trans dT
  · exact (Complex.abs_im_le_norm _).trans dT

theorem grid_cost :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ k (g : C.Grid k), g.Ready τ →
      ∃ B ≤ Real.exp (R*(1+k)), Stencil (C.near k) k g.code B := by
  obtain ⟨L,l,hL⟩ := scene_lipschitz h
  let D := (Fintype.card (SceneIx n):ℝ)*100*2*L
  have dn : 0 ≤ D := by unfold D; positivity
  refine ⟨2*D+3, by positivity, fun k g hg => ?_⟩
  have kn : (0:ℝ) ≤ k := by positivity
  have price (a : C.Lens k) (ha : C.Reliable τ k a) :
      Stencil (C.near k) k a.snap (D * Real.exp (3*k)) := by
    obtain ⟨r,hr,f⟩ := ha
    refine Camera.Clear.stencil f l (by positivity) ?_ (hL k)
    calc
      _ = D * ((k+1)*r) := by unfold D; ring
      _ ≤ D * (Real.exp k * Real.exp (2*k)) := by
        have := le_trans zero_le_one hr.1
        gcongr
        · exact Real.add_one_le_exp _
        · exact hr.2
      _ = _ := by rw [← Real.exp_add]; ring_nf
  refine ⟨_, ?_, (tagged_stencil _ _ (C.continuous_record k)).pair
    ((price _ hg.1).pair (price _ hg.2))⟩
  rw [zero_add, ← add_mul, ← two_mul]
  refine le_trans (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (by positivity)) ?_
  rw [← Real.exp_add]
  gcongr
  nlinarith

end

/-- From varying-stage waves with near tails. -/
theorem budget_of_tail {S : Roll K}
    (μ : ∀ k, UDual (C.G k) → Measure ℝ)
    (Ω : ∀ k, Measure (TimeGroup (C.G k)))
    (e : ∀ k, (C.score S k).Hears (μ k))
    (j : ∀ k, HasJumpFormula (fun F => spectralEnergy (μ k) (fun z => F z)) (Ω k))
    (tail : ∀ L, ∃ D, 0 ≤ D ∧ ∀ k, (C.near k).Tail (Ω k) L D k) :
    C.Budget S where
  tiles τ h k g hg := by
    obtain ⟨_,_,c⟩ := grid_cost h
    obtain ⟨_,_,s⟩ := c k g hg
    exact fun _ _ => s.tile (C.near_flows k)
  estimate τ h L := by
    obtain ⟨R,r,st⟩ := grid_cost h
    obtain ⟨D,d,t⟩ := tail (max 1 L)
    have l : 0 < max 1 L := lt_of_lt_of_le zero_lt_one (le_max_left ..)
    refine ⟨_,Panel.coefficient_pos l d r,fun k g hg _ _ _ ha hb len hv _ _ f w _ hw peak => ?_⟩
    obtain ⟨B,price,s⟩ := st k g hg
    exact Panel.list_bound (e k) (j k) (C.near_flows k) s (t k) l d r
      (Nat.cast_nonneg _) price ha hb (len.trans (le_max_right ..)) hv f w hw peak

end OAI.NumberTheory.Langlands.Reel
