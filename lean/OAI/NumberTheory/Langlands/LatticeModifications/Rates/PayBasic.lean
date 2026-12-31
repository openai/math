module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Pays
public import OAI.NumberTheory.Langlands.TailTensorBasic
import OAI.NumberTheory.Langlands.CoreBasic
import OAI.NumberTheory.Langlands.Length.Profile
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Cost and thickness calculus
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands

open scoped Ac
open Depths

variable {C : Ac} [Abel C] {X Y : C} {ι : Type*} {t v H : ℝ}

theorem push_fin_sup (f : Mor X Y) (I : Finset ι) (s : ι → Sb X) :
    f.push (I.sup s) = I.sup fun i => f.push (s i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I _ ih => simp only [Finset.sup_insert, Mor.push_sup, ih]

variable [TauDepth C]

theorem push_spend (f : Mor X Y) (t : ℝ) (S : Sb X) :
    f.push (spend t S) = spend t (f.push S) := by
  unfold spend
  rw [← Mor.seq_push, tau_nat, Mor.seq_push]

theorem spend_nonpos (ht : t ≤ 0) (S : Sb X) : spend t S = S := by
  rw [spend, tau_nonpos ht, Mor.aid_push]

@[simp] theorem spend_zero (S : Sb X) : spend 0 S = S := spend_nonpos le_rfl S

theorem spend_add (ht : 0 ≤ t) (hv : 0 ≤ v) (S : Sb X) :
    spend (t+v) S = spend t (spend v S) := by
  unfold spend
  rw [add_comm t, tau_add hv ht, Mor.seq_push]

theorem spend_le (t : ℝ) (S : Sb X) : spend t S ≤ S := by
  calc
    _ = spend t (S.incl.push ⊤) := by simp
    _ ≤ S := by
      rw [← push_spend]
      simpa using S.incl.push_le_range (spend t ⊤)

theorem spend_anti (h : t ≤ v) (S : Sb X) : spend v S ≤ spend t S := by
  rcases le_total t 0 with h' | h'
  · rw [spend_nonpos h']
    exact spend_le ..
  rw [← sub_add_cancel v t, spend_add (sub_nonneg.mpr h) h']
  exact spend_le ..

theorem spend_mono (t : ℝ) {S T : Sb X} (h : S ≤ T) : spend t S ≤ spend t T :=
  (tau t X).push_mono h

theorem spend_killed (hx : Killed t X) (S : Sb X) : spend t S = ⊥ := by
  rw [spend, killed_iff_tau.mp hx, Mor.zero_push]

@[simp] theorem spend_bot (t : ℝ) : spend t (⊥ : Sb X) = ⊥ :=
  Mor.push_bot _

theorem spend_sup (t : ℝ) (I : Finset ι) (s : ι → Sb X) :
    spend t (I.sup s) = I.sup fun i => spend t (s i) :=
  push_fin_sup ..

variable [Measured C] [LocalCore C]


theorem thick_nonneg (S : Sb X) : 0 ≤ thick S :=
  (len C).profile_nonneg ..

theorem thick_mono {S T : Sb X} (h : S ≤ T) : thick S ≤ thick T :=
  (len C).profile_monic (Sb.ofLE_monic h) 0

theorem thick_range (f : Mor X Y) : thick f.range ≤ (len C).profile X 0 :=
  (len C).profile_epic f.factor_epic 0

theorem thick_push_le (f : Mor X Y) (S : Sb X) :
    thick (f.push S) ≤ thick S := by
  simpa [Mor.range_seq, thick] using thick_range (S.incl ≫ₐ f)

theorem thick_top (X : C) : thick (⊤ : Sb X) = (len C).profile X 0 := by
  exact le_antisymm ((len C).profile_sub ..) <|
    (len C).profile_epic (Mor.epic_iff_range.mpr (Sb.range_incl ⊤)) _

@[simp] theorem thick_bot : thick (⊥ : Sb X) = 0 := by
  exact le_antisymm (by simpa using thick_range (0 : Mor (0:C) X))
    (thick_nonneg _)

theorem thick_sup (S T : Sb X) : thick (S ⊔ T) ≤ thick S + thick T := by
  have h := thick_range (bip.desc S.incl T.incl)
  rw [Length.profile_bip] at h
  refine (thick_mono (sup_le ?_ ?_)).trans h
  · simpa using Mor.range_seq_le bip.inl (bip.desc S.incl T.incl)
  · simpa using Mor.range_seq_le bip.inr (bip.desc S.incl T.incl)


theorem thick_fin_sup (I : Finset ι) (s : ι → Sb X) :
    thick (I.sup s) ≤ ∑ i ∈ I, thick (s i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
      rw [Finset.sup_insert, Finset.sum_insert hi]
      exact (thick_sup ..).trans (add_le_add le_rfl ih)

open MeasureTheory in
theorem scalar_eval [Subsingleton (Eval C)] : ∃ e, evlen e = len C := by
  have h : Nonempty (Eval C) := (evalLaw C).nonempty_of_neZero
  obtain ⟨e⟩ := h
  refine ⟨e, Length.ext fun Z => ?_⟩
  rw [← integral_evlen, show (fun y => evlen y Z) = (fun _ => evlen e Z) from
    funext fun y => by rw [Subsingleton.elim y e]]
  simp

variable [SemTensor C] [TailTensor C]

theorem tensor_spend_left (t : ℝ) (S : Sb X) (T : Sb Y) :
    (spend t S).tensor T = spend t (S.tensor T) := by
  rw [spend, spend, tau_tensor_right, Sb.push_tensor, Mor.aid_push]

theorem tensor_spend_right (t : ℝ) (S : Sb X) (T : Sb Y) :
    S.tensor (spend t T) = spend t (S.tensor T) := by
  rw [spend, spend, tau_tensor, Sb.push_tensor, Mor.aid_push]

variable [Subsingleton (Eval C)]

theorem profile_tensor_scalar (X Y : C) (t : ℝ) :
    (len C).profile (X ⊗ₒ Y) t = (len C).profile X t * (len C).profile Y t := by
  obtain ⟨e, he⟩ := scalar_eval (C := C)
  rw [← he]
  exact profile_tensor ..

theorem thick_tensor (S : Sb X) (T : Sb Y) :
    thick (S.tensor T) ≤ thick S * thick T := by
  apply (thick_range (S.incl ⊗ₐ T.incl)).trans
  rw [profile_tensor_scalar]
  exact le_rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
