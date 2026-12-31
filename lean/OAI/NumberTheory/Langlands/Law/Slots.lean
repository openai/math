module

public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.Length.LengthBipro
public import OAI.NumberTheory.Langlands.AFBasic
import Mathlib.Tactic.LinearCombination

/-! # Equal-slot frames -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Law.Slots
open Finset
open scoped Ac

variable {C D : Ac} [Abel C] [Abel D] {U X : C}
variable {ι : Type} (u : ι → Mor U X)

def span (S : Finset ι) : Sb X := S.sup (fun i => (u i).range)

@[simp] theorem empty : span u ∅ = ⊥ := by simp [span]

theorem mono : Monotone (span u) := fun _ _ h => sup_mono h

theorem congr {v : ι → Mor U X} {S : Finset ι} (h : ∀ i ∈ S, u i = v i) :
    span u S = span v S :=
  sup_congr rfl (fun i hi => congrArg Mor.range (h i hi))

theorem insert_span [DecidableEq ι] (S : Finset ι) (i : ι) :
    span u (insert i S) = (u i).range ⊔ span u S :=
  sup_insert

theorem union [DecidableEq ι] (S T : Finset ι) :
    span u (S ∪ T) = span u S ⊔ span u T :=
  sup_union

theorem map {b : AF C D} (hb : b.Exact) (S : Finset ι) :
    span (fun i => b.map (u i)) S = b.sub (span u S) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [empty, empty, b.sub_bot]
  | insert _ _ _ ih => rw [insert_span, insert_span, ih, hb.sub_sup, hb.sub_range]

theorem push [DecidableEq ι] (σ : Equiv.Perm ι)
    (g : Mor X X) (h : ∀ i, u i ≫ₐ g = u (σ i)) (S : Finset ι) :
    g.push (span u S) = span u (S.image σ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih =>
    rw [insert_span, g.push_sup, ← Mor.range_seq, h, ih, image_insert, insert_span]

variable [Measured C]

def Together (S : Finset ι) : Prop :=
  rk (span u S) = #S * len C U

theorem together_empty : Together u ∅ := by simp [Together, Sb.rk_bot]

private theorem subadd (V W : Sb X) : rk (V ⊔ W) ≤ rk V + rk W := by
  rw [← rk_sup_add_rk_inf]
  exact le_add_of_nonneg_right ((len C).nonneg _)

theorem upper (S : Finset ι) : rk (span u S) ≤ #S * len C U := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (together_empty u).le
  | insert i S hi ih =>
    rw [insert_span, card_insert_of_notMem hi, Nat.cast_add, add_comm, Nat.cast_one, add_mul, one_mul]
    exact (subadd ..).trans (add_le_add ((len C).rk_le_src (u i)) ih)

namespace Together

variable {u} {S : Finset ι}

theorem map [Measured D] (h : Together u S) {b : AF C D} (hb : b.Scales 1) :
    Together (fun i => b.map (u i)) S := by
  unfold Together
  rw [Slots.map u hb.exact, hb.len_eq]
  exact (hb.sb_eq _).trans h

theorem sub (h : Together u S) {T : Finset ι} (ht : T ⊆ S) : Together u T := by
  classical
  refine (upper u T).antisymm ?_
  have a := subadd (span u (S \ T)) (span u T)
  rw [← Slots.union, sdiff_union_of_subset ht, h] at a
  have p : (#(S \ T) : ℝ) + #T = #S := by exact_mod_cast card_sdiff_add_card_eq_card ht
  linear_combination a + upper u (S \ T) + p * len C U

theorem inter [DecidableEq ι] {S T : Finset ι} (h : Together u (S ∪ T)) :
    span u (S ∩ T) = span u S ⊓ span u T := by
  apply eq_of_le_of_rk_ge (le_inf (mono u inter_subset_left) (mono u inter_subset_right))
  have a := rk_sup_add_rk_inf (span u S) (span u T)
  rw [← Slots.union, h, h.sub subset_union_left,h.sub subset_union_right] at a
  rw [h.sub (inter_subset_left.trans subset_union_left)]
  have p : (#(S ∪ T) : ℝ) + #(S ∩ T) = #S + #T := by
    exact_mod_cast card_union_add_card_inter S T
  linear_combination a - p * len C U

variable [Fintype ι] (h : Together u univ) (eq : Fintype.card ι * len C U = len C X)
include h

include eq in
theorem top : span u univ = ⊤ := by
  apply eq_of_le_of_rk_ge le_top
  rw [h, card_univ, eq, Sb.rk_top]

theorem supermod [DecidableEq ι] (W : Sb X) (S T : Finset ι) :
    rk (W ⊓ span u S) + rk (W ⊓ span u T) ≤
      rk (W ⊓ span u (S ∩ T)) + rk (W ⊓ span u (S ∪ T)) := by
  rw [← rk_sup_add_rk_inf, add_comm, inf_inf_inf_comm, inf_idem,
    (h.sub (subset_univ (S ∪ T))).inter, Slots.union]
  exact add_le_add le_rfl (rk_mono (sup_le
    (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right)))

include eq in
theorem permutation (σ : Equiv.Perm ι) :
    ∃ g : IsoA X X, ∀ i, u i ≫ₐ g.hom = u (σ i) := by
  have hi : (bipro.desc u).IsIso := by
    have d : (bipro.desc u).Epic := by
      rw [Mor.epic_iff_range, eq_top_iff, ← h.top eq]
      exact Finset.sup_le fun i _ => by
        rw [← bipro.incl_desc u i]; exact Mor.range_seq_le ..
    have e := (len C).rk_epic d
    refine (len_faithful C).isIso_iff.mpr ⟨?_,e⟩
    rw [e, Length.apply_bipro,sum_const,card_univ,nsmul_eq_mul, eq]
  let g := hi.iso.inv ≫ₐ bipro.desc (u ∘ σ)
  have p (i) : u i ≫ₐ g = u (σ i) := by
    rw [← bipro.incl_desc u i, Mor.seq_assoc]
    change _ ≫ₐ hi.iso.hom ≫ₐ hi.iso.inv ≫ₐ _ = _
    rw [IsoA.hom_inv_seq,bipro.incl_desc]
    rfl
  have d : g.Epic := by
    rw [Mor.epic_iff_range, eq_top_iff, ← h.top eq]
    refine Finset.sup_le fun i _ => ?_
    obtain ⟨i,rfl⟩ := σ.surjective i
    rw [← p]; exact Mor.range_seq_le ..
  have e := (len C).rk_epic d
  exact ⟨((len_faithful C).isIso_iff.mpr ⟨e,e⟩).iso,p⟩

end Together
end OAI.NumberTheory.Langlands.Law.Slots
