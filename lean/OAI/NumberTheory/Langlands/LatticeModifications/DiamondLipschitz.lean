module

public import OAI.NumberTheory.Langlands.LatticeModifications.DiamondCell

public import OAI.NumberTheory.Langlands.LatticeModifications.DiamondLength
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.CategoryTheory.Langlands.LocalProfileTensor

/-!
# Diamond gap bound
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open scoped Ac
open Depths MeasureTheory

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C] [Subsingleton (Eval C)]
  {X Y : C} {x : Sb X} {y : Sb Y} {h : ℝ}
local notation "p" => Length.profile (len C)

omit [Subsingleton (Eval C)] in
lemma diamond_bot_right (h : ℝ) (x : Sb X) :
    diamond h x (⊥ : Sb Y) = ⊥ := by
  have b : (⊥ : Sb Y).incl = 0 := by
    rw [← Mor.seq_aid (⊥ : Sb Y).incl, ← Mor.range_le_ker_iff, Sb.range_incl]; exact bot_le
  have a : x.incl ⋆ₐ (0 : Mor (⊥ : Sb Y).obj Y) = 0 := by
    have e : X ◁ₛ (0 : Mor (⊥ : Sb Y).obj Y) = 0 := (sLeft X).map_zero ..
    have f := congrArg ((x.incl ▷ₛ _ ≫ₐ ·)) e
    rwa [← sMap_seq, Mor.seq_aid, Mor.aid_seq, Mor.seq_zero] at f
  rw [diamond, b, a, Mor.seq_zero, Mor.range_zero]

omit [TauDepth C] [LocalCore C] [SemTensor C] [TailTensor C] [StarTensor C]
  [WindowTensor C] [Subsingleton (Eval C)] in
lemma cost_price {Z : C} (a b : Sb Z) :
    gap a b = len C (b.proj.push a).obj := by
  rw [Sb.gap_eq_rk, Length.rk, Mor.range_seq, Sb.range_incl]
  rfl

lemma diamond_profile_cell {a : Sb X} {b : Sb Y}
    (hx : Killed h x.obj) (hy : Killed h y.obj) (ha : a ≤ x) (hb : b ≤ y)
    {z : Sb (X ⋆ₒ Y)} (h₁ : diamond h a y ≤ z) (h₂ : diamond h x b ≤ z)
    (t : ℝ) :
    p (z.proj.push (diamond h x y)).obj t ≤
     p (a.proj.push x).obj t * p (b.proj.push y).obj t := by
  obtain ⟨f, hf⟩ := diamond_cell hx hy ha hb h₁ h₂
  rw [← ProfileTensor.profile_tensor]
  exact (len C).profile_epic hf _

lemma diamond_gap_cell {a : Sb X} {b : Sb Y}
    (hx : Killed h x.obj) (hy : Killed h y.obj) (ha : a ≤ x) (hb : b ≤ y)
    {z : Sb (X ⋆ₒ Y)} (h₁ : diamond h a y ≤ z) (h₂ : diamond h x b ≤ z) :
    gap (diamond h x y) z ≤ gap x a * p (b.proj.push y).obj 0 := by
  rw [cost_price, cost_price]
  have kh := killed_cut_push (killed_diamond hx y) z.proj
  have kx := killed_cut_push hx a.proj
  rw [← (len C).integral_profile_total kh, ← (len C).integral_profile_total kx,
    ← integral_mul_const]
  apply integral_mono_ae ((len C).integrableOn_profile kh)
    (((len C).integrableOn_profile kx).mul_const _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (diamond_profile_cell hx hy ha hb h₁ h₂ _).trans
    (mul_le_mul_of_nonneg_left ((len C).profile_anti _ (le_of_lt ht)) ((len C).profile_nonneg ..))

lemma diamond_gap_left {a : Sb X} (hx : Killed h x.obj) (ha : Killed h a.obj)
    (hy : Killed h y.obj) :
    gap (diamond h x y) (diamond h a y) ≤ gap x a * p y.obj 0 := by
  have t := diamond_gap_cell (killed_cut_sup hx ha) hy le_sup_right bot_le le_rfl
    (by rw [diamond_bot_right]; exact bot_le)
  rw [diamond_sup_left hx ha hy, gap_eq, sup_assoc, sup_idem, ← gap_eq, gap_eq (x ⊔ a),
    sup_assoc, sup_idem, ← gap_eq] at t
  refine t.trans (mul_le_mul_of_nonneg_left ?_ (gap_nonneg ..))
  have e := (len C).profile_epic (y.incl ≫ₐ (⊥ : Sb Y).proj).factor_epic 0
  simpa only [Mor.range_seq, Sb.range_incl] using e


omit [TauDepth C] [LocalCore C] [SemTensor C] [TailTensor C] [StarTensor C]
    [WindowTensor C] [Subsingleton (Eval C)] in
lemma cost_injective {f : Mor X Y} (hf : f.Monic) (a b : Sb X) :
    gap (f.push a) (f.push b) = gap a b := by
  rw [gap_eq, ← Mor.push_sup, gap_eq]
  exact congrArg₂ (· - ·) ((len C).sb_push_monic hf _) ((len C).sb_push_monic hf _)

lemma diamond_gap_right {b : Sb Y} (hx : Killed h x.obj)
    (hy : Killed h y.obj) (hb : Killed h b.obj) :
    gap (diamond h x y) (diamond h x b) ≤ p x.obj 0 * gap y b := by
  rw [← cost_injective (sBraid X Y).hom_monic, diamond_braid _ _ hx hy,
    diamond_braid _ _ hx hb, mul_comm]
  exact diamond_gap_left hy hb hx

end OAI.NumberTheory.Langlands.LatticeModifications
