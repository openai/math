module

public import OAI.Probability.Langlands.WeightedSep.API
public import OAI.Probability.Langlands.Bucket
public import OAI.NumberTheory.Langlands.Score.ArrayMotion
public import OAI.NumberTheory.Langlands.Score.NormalizedLaw
import OAI.NumberTheory.Langlands.PairInd

/-!
# Test costs and quality
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.WeightedSep

open NumberTheory.Langlands

open Score Real

section

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

/-- Read a score, either directly or as indicator of its positive cut. -/
def view : Mode → Score L → Score L
  | .score, F => F
  | .bit, F => ind (F.gt 0)

/-- Second moment in selected mode. -/
def mass (m : Mode) (F : Score L) := (view m F).nd2 0 ^ 2

theorem view_l2 (m) {F : Score L} (h : F.L2) : (view m F).L2 := by
  cases m
  · exact h
  · exact (bounded_ind _).l2

omit [Ranked L] [CutOK L] in
theorem view_zero (m) : view m (0 : Score L) = 0 := by
  cases m
  · rfl
  · ext t
    simp [view, show (0 : Score L) = constant 0 from rfl]

theorem view_map (m) (F : Score L) {K : Type*} [CompleteLattice K] [Ranked K] [CutOK K]
    (f : RankHom L K) : view m (f.mapScore F) = f.mapScore (view m F) := by
  cases m <;> simp [view]

theorem bit_cost (F G : Score L) :
    (view .bit F).nd2 (view .bit G) ^ 2 = nrdist (F.gt 0) (G.gt 0) := by
  rw [nd2_sq_eq, view, view, d2_sq (bounded_ind _).l2 (bounded_ind _).l2]
  simp [nrdist, rdist, gap]
  rw [inf_comm (G.gt _)]
  ring

theorem mass_bit (F : Score L) : mass .bit F = nrk (F.gt 0) := by
  rw [mass, nd2_zero_sq, view, npair, ind_pair_ind, inf_idem]
  rfl

theorem bit_cap (F G : Score L) :
    (view .bit F).nd2 (view .bit G) ^ 2 ≤ 1 := by
  rw [bit_cost, nrdist, rdist_eq]
  exact div_le_one_of_le₀ ((sub_le_self _ (rk_nonneg _)).trans (rk_mono le_top)) (rk_nonneg _)

theorem bit_triangle (F G H : Score L) :
    (view .bit F).nd2 (view .bit H) ^ 2 ≤
      (view .bit F).nd2 (view .bit G) ^ 2 + (view .bit G).nd2 (view .bit H) ^ 2 := by
  rw [bit_cost, bit_cost, bit_cost, nrdist, nrdist, nrdist, ← add_div]
  exact div_le_div_of_nonneg_right (rdist_triangle ..) (rk_nonneg _)

end

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {E : C}
  {I J K : Type} [Finite I] [Finite J] [Finite K]

/-- Array of scores. -/
abbrev Panel (I : Type) [Finite I] (E : C) := Score (Sb (copies I E))

variable (m : Mode) (F : Panel I E)

theorem tile_zero (e : J ≃ K × I) : (0 : Panel I E).tile e = 0 :=
  RankHom.mapScore_zero _

theorem view_tile (e : J ≃ K × I) :
    view m (F.tile e) = (view m F).tile e :=
  view_map ..

theorem view_direct {X : I → C} (A : ∀ i, Score (Sb (X i))) :
    view m (direct A) = direct (fun i => view m (A i)) := by
  cases m
  · rfl
  · ext t
    simp only [view, ge_ind, gt_direct, ge_direct]
    split_ifs <;> simp

/-- Switch cost benchmark. -/
def target : Mode → ℝ
  | .score => 1.98
  | .bit => 1/2

theorem target_le : target m ≤ 2 := by cases m <;> norm_num [target]

/-- Global quality, with slack. -/
structure Good (ε : ℝ) (F : Panel I E) : Prop where
  pos : 0 < len C E
  bound : F.InRange (-20) 20
  norm : mass .score F ≤ 1
  fraction : |mass .bit F - 1/2| ≤ ε
  strong (m : Mode) : target m - ε ≤ (view m F).switch ^ 2

theorem switch_bit :
    (view .bit F).switch ^ 2 = cutSwitch (F.gt 0) := by
  rw [switch, replicate, ← view_tile, ← view_tile, bit_cost, gt_tile, gt_tile]
  rfl

variable {ε : ℝ} {F}

theorem Good.l2 (h : Good ε F) : F.L2 := Bounded.l2 ⟨_,_,h.bound⟩

theorem Good.mass_le (h : Good ε F) : mass m F ≤ 1 := by
  cases m
  · exact h.norm
  · rw [mass, ← view_zero .bit]
    exact bit_cap ..

theorem Good.weaken {δ : ℝ} (h : Good ε F) (hδ : ε ≤ δ) : Good δ F :=
  ⟨h.pos, h.bound, h.norm, h.fraction.trans hδ, fun n =>
    (sub_le_sub_left hδ _).trans (h.strong n)⟩

/-- One test of arbitrary positive width. -/
structure Test (I : Type) [Finite I] where
  H : Type
  [finite : Finite H]
  [nonempty : Nonempty H]
  g : MatIso (H × I) (H × I)

attribute [instance] Test.finite Test.nonempty

def Test.width (r : Test I) := Nat.card r.H

theorem Test.pos (r : Test I) : 0 < r.width := Nat.card_pos

variable [QLinear C]

def Test.cost (r : Test I) (m : Mode) (F : Panel I E) :=
  ((view m F).replicate r.H).moved2 r.g ^ 2

theorem view_act (F : Panel I E) (g : MatIso I J) :
    view m (g.act F) = g.act (view m F) :=
  view_map ..

theorem Test.cost_bit (r : Test I) (F : Panel I E) :
    r.cost .bit F = cutDisp r.g (F.gt 0) := by
  rw [cost, moved2, replicate, ← view_tile, ← view_act, bit_cost, MatIso.gt_act, gt_tile]
  rfl

theorem moved_bound (h : F.L2) (hm : F.nd2 0 ^ 2 ≤ 1) (g : MatIso I I) :
    F.moved2 g ≤ 2 := by
  have ht : |F.moved2 g - (0 : Panel I E).moved2 g| ≤ 2 * F.nd2 0 := abs_moved2_sub h (bounded_constant 0).l2 g
  rw [show (0 : Panel I E).moved2 g = 0 by
    rw [moved2, MatIso.act, RankHom.mapScore_zero, nd2_self]] at ht
  nlinarith [(abs_le.mp ht).2]

theorem Good.cost_cap (h : Good ε F) (r : Test I) : r.cost m F ≤ cap m := by
  cases m
  · change (F.replicate r.H).moved2 r.g ^ 2 ≤ 4
    have hm : (F.replicate r.H).nd2 0 ^ 2 ≤ 1 := by
      rw [replicate, ← tile_zero (K := r.H) (Equiv.refl _), nd2_tile]
      exact h.norm
    exact (pow_le_pow_left₀ (moved2_nonneg ..)
      (moved_bound (h.l2.replicate _) hm r.g) _).trans (by norm_num)
  · rw [Test.cost, moved2, replicate, ← view_tile, ← view_act]
    exact bit_cap ..

theorem Good.cost_le (h : Good ε F) (r : Test I) : r.cost m F ≤ 4 :=
  (h.cost_cap _ _).trans (by cases m <;> norm_num [cap])

end OAI.Probability.Langlands.WeightedSep
