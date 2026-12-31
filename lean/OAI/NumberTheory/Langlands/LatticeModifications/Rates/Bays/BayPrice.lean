module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Bays
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Registrar

/-!
# Packing bids and asks across banks

The register labels all have generic length one. This extends the
binary rectangular formalism to arbitrarily many banks.
-/

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Bays

open CategoryTheory.Langlands

open scoped Ac
open Depths

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  {X Y Z : FB C} {H : ℝ}

open Lab
variable {K : LabelKit} {ι : Type} [inst : Fintype ι]
  (R : KitRep K (FB C)) (A : ι → Lab K)

def Simple := ∀ L : Lab K, rk (⊤ : Strip (R.wire L)) = 1

variable (h : Simple R)

include h

lemma rk_mat (s : PartsCut R A) : rk (mat R A s) = ∏ i, rk (s i) := by
  classical
  induction ι, inst using pivot_induction with
  | empty => rw [mat_empty,h,Fintype.prod_empty]
  | pivot ι i ih =>
    rw [mat_peel _ _ _ i,Sash.rk_box,ih,Fintype.prod_eq_mul_prod_subtype_ne (fun j => rk (s j)) i]

lemma mat_le {s : PartsCut R A} {w : ι → ℝ} (hw : ∀ i, rk (s i) ≤ w i) :
    rk (mat R A s) ≤ ∏ i, w i := by
  rw [rk_mat R A h]
  exact Finset.prod_le_prod₀ (fun _ _ => (len _).sb_nonneg _) (fun i _ => hw i)

/-- All prices quoted through a common registrar can simultaneously
be added across banks. -/
theorem hawk (H : ℝ) (f : ∀ i, Registrar (R.wire (A i)))
    {k : PartsCut R A} (hf : ∀ i, (f i).Veil H (k i)) :
    ∃ g : Registrar (hall R A), g.Veil H (curtain R A k) ∧
      ∀ (b : Bool) (s : PartsCut R A) (a d w : ι → ℝ),
        (∀ i, (f i).Quotes H b (s i) (a i) (d i * w i)) →
        (∀ i, rk (s i) ≤ w i) →
        g.Quotes H b (mat R A s) (∑ i, a i) ((∑ i, d i) * ∏ i, w i) := by
  classical
  induction ι, inst using pivot_induction with
  | empty =>
    refine ⟨.idle _,by rw [curtain_empty]; exact Registrar.veil_bot ..,?_⟩
    intro b s a d w _ _
    rw [Fintype.sum_empty,Fintype.sum_empty,zero_mul]
    exact Registrar.idle_quotes ..
  | pivot ι i ih =>
    obtain ⟨g,v,q⟩ := ih (wing A i) (fun j => f j) (k := fun j => k j) (fun j => hf j)
    refine ⟨(sash R A i).pair (f i) g,?_,?_⟩
    · rw [curtain_peel _ _ _ i]
      exact Sash.pair_veil _ (hf i) v
    intro b s a d w ha hw
    rw [mat_peel _ _ _ i,Fintype.sum_eq_add_sum_subtype_ne a i,
      Fintype.sum_eq_add_sum_subtype_ne d i,Fintype.prod_eq_mul_prod_subtype_ne w i]
    exact Sash.pair_quotes _ (ha i) (q b _ _ _ _ (fun j => ha j) (fun j => hw j))
      (hw i) (mat_le _ _ h fun j => hw j)

theorem blackout {s k : PartsCut R A} {a d w : ι → ℝ}
    (ha : ∀ i, Blackout (genRed H (s i)) (genRed H (k i)) (a i) (d i * w i))
    (hw : ∀ i, rk (s i) ≤ w i) :
    Blackout (genRed H (mat R A s)) (genRed H (curtain R A k))
      (∑ i, a i) ((∑ i, d i) * ∏ i, w i) := by
  classical
  induction ι, inst using pivot_induction with
  | empty =>
    rw [Fintype.sum_empty,Fintype.sum_empty,zero_mul]
    exact .free le_rfl le_rfl
  | pivot ι i ih =>
    rw [mat_peel _ _ _ i,curtain_peel _ _ _ i,
      Fintype.sum_eq_add_sum_subtype_ne a i,
      Fintype.sum_eq_add_sum_subtype_ne d i,Fintype.prod_eq_mul_prod_subtype_ne w i]
    exact Sash.box_blackout _ (ha i) (ih _ (fun j => ha j) (fun j => hw j))
      (hw i) (mat_le _ _ h fun j => hw j)

theorem pardons {α : Type*} [Fintype α] {s : α → PartsCut R A} {k l : PartsCut R A} {d w : ι → ℝ}
    (p : ∀ i, Pardons (fun x => genRed H (s x i))
      (genRed H (k i)) (genRed H (l i)) (d i * w i))
    (hw : ∀ x i, rk (s x i) ≤ w i)
    (D : ∀ i, 0 ≤ d i) (W : ∀ i, 0 ≤ w i) :
    Pardons (fun x => genRed H (mat R A (s x))) (genRed H (curtain R A k))
      (genRed H (curtain R A l)) ((∑ i, d i) * ∏ i, w i) := by
  classical
  induction ι, inst using pivot_induction with
  | empty =>
    rw [curtain_empty,curtain_empty,Fintype.sum_empty,zero_mul]
    exact .basic (gap_nonpos.mpr le_rfl)
  | pivot ι i ih =>
    rw [curtain_peel _ _ k i,curtain_peel _ _ l i,
      Fintype.sum_eq_add_sum_subtype_ne d i,Fintype.prod_eq_mul_prod_subtype_ne w i]
    simp_rw [mat_peel R A _ i]
    refine Sash.box_pardons _ (p i)
      (ih _ (fun j => p j) (fun x j => hw x j) (fun j => D j) (fun j => W j))
      (mul_nonneg (D i) (W i)) ?_ (fun x => hw x i)
      (fun x => mat_le _ _ h fun j => hw x j)
    exact mul_nonneg (Finset.sum_nonneg fun j _ => D j)
      (Finset.prod_nonneg fun j _ => W j)

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Bays
