module

public import OAI.NumberTheory.Langlands.Tensor.PlacementAPI
public import OAI.NumberTheory.Langlands.Tensor.Price.FlatGap

/-! # Translation invariance in flat spaces -/

noncomputable section
namespace OAI.NumberTheory.Langlands.Tensor.Price

variable {X Y K α : Type} [Field K] [Finite α]
  [AddCommGroup X] [Module ℝ X] {p : Price X K} {τ : Tariff K}

omit [Module ℝ X] in
lemma mid_const (f : X → ℝ) (hb : BddAbove (Set.range f))
    (hm : ∀ x y z, z + z = x + y → f z ≤ 2⁻¹ * f x + 2⁻¹ * f y) (x : X) :
    f x = ⨆ z, f z := by
  have h : (⨆ z, f z) ≤ 2⁻¹ * f x + 2⁻¹ * (⨆ z, f z) := by
    refine ciSup_le fun z => (hm x (z+z-x) z (by abel)).trans ?_
    exact add_le_add_right
      (mul_le_mul_of_nonneg_left (le_ciSup hb _) (by norm_num)) _
  exact le_antisymm (le_ciSup hb x) (by linarith)

lemma mid_gaps (h : p.FlatGap τ) {x y z} (e : z+z = x+y) :
    p.gap τ x z = 2⁻¹ * p.gap τ x y ∧ p.gap τ z y = 2⁻¹ * p.gap τ x y := by
  have he : p.gap τ x z = p.gap τ z y := by
    rw [← h.add (z-x)]
    congr 1
    · abel
    · rw [show z-x+z = z+z-x by abel,e]
      abel
  have k := h.smul 2 x z
  rw [abs_of_pos (by norm_num : (0:ℝ)<2),two_smul,two_smul,e,h.add] at k
  constructor <;> linarith

namespace Law

variable [PlacementAPI] (hp : p.Law τ) (hna : τ.side = 0) (hf : p.FlatGap τ)
include hp hna hf

public theorem eval_shift_map (A : Format Y α) (t : α → K) (f : Y → X) (v : X) :
    p.eval (A.map fun i => v + f i) t = p.eval (A.map f) t := by
  by_cases ht : t = 0
  · exact (hp.bot_iff.mpr ht).trans (hp.bot_iff.mpr ht).symm
  have ef (B : Format X α) : ∃ r : ℝ, p.eval B t = ↑r := by
    obtain ⟨r,hr⟩ := WithBot.ne_bot_iff_exists.mp (mt hp.bot_iff.mp ht : p.eval B t ≠ ⊥)
    exact ⟨r,hr.symm⟩
  choose F hF using ef
  have mid (x y z : Y → X) (h : ∀ i, z i + z i = x i + y i) :
      F (A.map z) ≤ 2⁻¹ * F (A.map x) + 2⁻¹ * F (A.map y) := by
    have H := hp.eval_convex hna A t x y z (by norm_num) (by norm_num)
      (by norm_num) (fun i => (mid_gaps hf (h i)).1) (fun i => (mid_gaps hf (h i)).2)
    simpa only [hF, ← WithBot.coe_mul, ← WithBot.coe_add,WithBot.coe_le_coe] using H
  have coin (x : X) : F (A.map fun _ => x) = F (.single 0) := by
    apply WithBot.coe_eq_coe.mp
    rw [← hF,← hF, hp.single, ← hp.single x]
    congr 1
    ext w a b
    rw [Format.map_eqAt, Format.single_eqAt]
    exact ⟨fun h e => A.sep (fun j => h j e.symm),
      fun h j e => (h e.symm) ▸ A.eqAt_refl _ _⟩
  let g (x) := F (A.map fun i => x + f i)
  have hb : BddAbove (Set.range g) := by
    refine ⟨2⁻¹ * F (.single 0) + 2⁻¹ * F (A.map fun i => f i + f i), ?_⟩
    rintro _ ⟨x,rfl⟩
    rw [← coin (x+x)]
    exact mid _ _ _ (fun i => by abel)
  have hm (x y z : X) (e : z+z = x+y) : g z ≤ 2⁻¹*g x + 2⁻¹*g y := by
    apply mid
    intro i
    calc
      _ = (z+z)+(f i+f i) := by abel
      _ = _ := by rw [e]; abel
  rw [hF,hF]
  congr 1
  simpa [g] using (mid_const g hb hm v).trans (mid_const g hb hm 0).symm

public theorem eval_shift (v : X) (A : Format X α) (t : α → K) :
    p.eval (A.map (v + ·)) t = p.eval A t := by
  have e : A.map id = A := by ext; simp
  exact (hp.eval_shift_map hna hf A t id v).trans (by rw [e])

end Law
end OAI.NumberTheory.Langlands.Tensor.Price
