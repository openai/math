module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Matin
import OAI.CategoryTheory.Langlands.GenRedGap
import OAI.CategoryTheory.Langlands.ReductionTensor
import OAI.CategoryTheory.Langlands.LocalProfileTensor
import OAI.CategoryTheory.Langlands.TailTensorExact
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.Combinatorics.Langlands.GapSup

/-!
# Cost of a sharp probe
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot

open CategoryTheory.Langlands

open scoped Ac Topology
open Cyc Filter

variable {p : ℕ} [Fact p.Prime]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [GenericKit.{0}] [LocalCore C] [SemTensor C] [TailTensor C]
variable [Subsingleton (Eval C)]
  {V : FB C}

lemma rk_tensor_win_top {t : ℝ} (W : Sb (win t V)) (Q : FB C) :
    rk (W.tensor (⊤ : Sb (win t Q))) = rk W * len (FG C) (gen C Q) := by
  obtain ⟨e⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure (evalLaw C)
  rw [Sb.tensor_top, len_gen]
  change (len C).rk (W.incl ▷ₐ win t Q) = len C W.obj * _
  rw [(len C).rk_monic (monic_tensor_win _ (killed_win ..) W.incl_monic),
    ← evlen_eq_scalar e]
  exact evlen_tensor_win e ((killed_win ..).monic W.incl_monic) _

lemma gap_tensor_win_top {t : ℝ} (X Y : Sb (win t V)) (Q : FB C) :
    gap (X.tensor (⊤ : Sb (win t Q))) (Y.tensor ⊤) =
      gap X Y * len (FG C) (gen C Q) := by
  rw [gap_eq, gap_eq, ← Sb.sup_tensor, rk_tensor_win_top, rk_tensor_win_top, sub_mul]

lemma eventually_union_red {C' : Ac.{0}} [Abel C'] [TauDepth C'] [Measured C']
    [LengthComplete C'] {X : FB C'} (a b : Sb (gen C' X)) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ t in atTop,
      t * (rk (a ⊔ b) - δ) ≤ rk (genRed t a ⊔ genRed t b) := by
  filter_upwards [(tendsto_gap_genRed a b).eventually
    (le_mem_nhds (sub_lt_self (gap a b) hd)), eventually_gt_atTop 0] with t h ht
  have h' := (le_div_iff₀' ht).mp h
  rw [gap_eq, gap_eq, rk_genRed, max_eq_left ht.le] at h'
  linarith only [h']

lemma eventually_pull_red {C' : Ac.{0}} [Abel C'] [TauDepth C'] [Measured C']
    [LengthComplete C'] {X Y : FB C'} (f : Mor X Y) (b : Sb (gen C' Y))
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ t in atTop,
      gap (((win t).map f).pull (genRed t b))
        (genRed t (((gen C').map f).pull b)) ≤ t * δ := by
  filter_upwards [(tendsto_gap_push_genRed f ⊤ b).eventually (le_mem_nhds
    (sub_lt_self _ hd)), eventually_gt_atTop 0] with t h ht
  have h' := (le_div_iff₀' ht).mp h
  rw [Mor.gap_gc, Mor.gap_gc, genRed_top, gap_eq, gap_eq,
    top_sup_eq, top_sup_eq, ← genRed_top t,
    rk_genRed, max_eq_left ht.le] at h'
  rw [gap_eq, sup_eq_left.mpr (genRed_le_pull t b f), rk_genRed, max_eq_left ht.le]
  linarith only [h']


namespace Glass

open Combinatorics.Langlands

variable {d : Diary p C} {g : Glass d V} {t η : ℝ}
variable {y : ℤ → Sb (gen C V)}

omit [Subsingleton (Eval C)] in
lemma bg_le (g : Glass d V) (z : K p) (t : ℝ) :
    g.bg z t ≤ genRed t (g.union z) :=
  sup_le (genRed_mono t le_sup_left) (genRed_mono t le_sup_right)

omit [Subsingleton (Eval C)] in
lemma cost_shift (g : Glass d V) (z z' : K p) (t : ℝ) (W : Sb (win t V)) :
    g.cost z t W ≤
      g.cost z' t W + dist (genRed t (g.b z)) (genRed t (g.b z')) := by
  apply sub_le_iff_le_add'.mp
  apply (sub_rk_le_gap ..).trans
  refine (gap_sup₂ ..).trans ?_
  rw [gap_self, add_zero]
  refine (gap_sup₂ ..).trans ?_
  rw [gap_self, zero_add]
  exact gap_le_rdist ..

omit [Subsingleton (Eval C)] in
private lemma shrink (h : g.Sharp y η) (j : ℤ) (ht : 0 < t) :
    rdist (genRed t (g.screen (base p j)))
      ((genRed t (y j)).tensor (⊤ : Sb (win t g.Q))) ≤ t * (η * g.amp) := by
  rw [← genRed_top t, ← genRed_tensor]
  refine ((genRedMono t _).rdist_le ..).trans ?_
  rw [genRedMono_scale, max_eq_left ht.le]
  exact mul_le_mul_of_nonneg_left (h.focused j) ht.le

/-- Uniform far-side upper estimate. -/
lemma Sharp.upper (h : g.Sharp y η) (j : ℤ) (ht : 0 < t) (W : Sb (win t V)) :
    g.cost (base p j) t W ≤
      t * rk (g.union (base p 0)) +
        (gap W (genRed t (y j)) * g.amp + t * (η * g.amp)) := by
  apply (rk_mono (sup_le_sup (bg_le g _ _) le_rfl)).trans
  have he := rk_genRed t (g.union (base p j))
  rw [max_eq_left ht.le, h.flat j] at he
  rw [← he]
  rw [sup_comm, ← sub_le_iff_le_add', ← gap_eq, Mor.gap_gc]
  refine (gap_anti_right (genRed_le_pull ..) _).trans ?_
  rw [← gap_tensor_win_top _ _ g.Q]
  refine (gap_triangle ..).trans (add_le_add le_rfl ((gap_le_rdist ..).trans ?_))
  rw [rdist_comm]
  exact shrink h j ht

/-- Uniform over arbitrary tests in the center window. -/
lemma Sharp.lower (h : g.Sharp y η) (hp : 0 < η) :
    ∀ᶠ t in atTop, ∀ W : Sb (win t V),
      t * (rk (g.union (base p 0)) - η*g.amp) +
        (gap W (genRed t (y 0)) * g.amp - t * (η*g.amp) - t * (η*g.amp))
          ≤ g.cost (base p 0) t W := by
  have hp' := mul_pos hp g.pos
  let z := base p 0
  filter_upwards [eventually_union_red g.a (g.b z) hp',
    eventually_pull_red g.f (g.union z) hp', eventually_gt_atTop 0] with t h₁ h₂ ht W
  rw [← gap_tensor_win_top _ _ g.Q]
  unfold cost
  rw [sup_comm]
  change _ ≤ rk (g.bg z t) at h₁
  refine (add_le_add h₁ le_rfl).trans ?_
  rw [← le_sub_iff_add_le', ← gap_eq, Mor.gap_gc]
  refine le_trans ?_ (gap_anti_right (((win t).map g.f).pull_mono (bg_le g z t)) _)
  rw [sub_le_iff_le_add]
  refine le_trans ?_ (add_le_add le_rfl h₂)
  rw [sub_le_iff_le_add]
  exact (gap_triangle ..).trans
    (add_le_add (gap_triangle ..) ((gap_le_rdist ..).trans (shrink h 0 ht)))

end Glass
end OAI.NumberTheory.Langlands.LatticeModifications.Slot
