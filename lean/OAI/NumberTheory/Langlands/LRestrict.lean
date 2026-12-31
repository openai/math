module

public import OAI.NumberTheory.Langlands.LGap
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith

/-!
# Restriction, projection, and gap

A finite-window rank inequality bounds restriction + projection
defects below by total. To see additivity of the limiting gap,
if L ≤ M insert the lattice obtained from L by adjoining the
restriction of M; and the dual construction.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open scoped Ac ENNReal
open Filter Topology

theorem Length.rk_short {C : Ac} [Abel C] {X Y Z X' Y' Z' : C}
    (ℓ : Length C ℝ) {i : Mor X Y} {p : Mor Y Z} {j : Mor X' Y'} {q : Mor Y' Z'}
    (h : ShortExactA i p) (k : ShortExactA j q)
    {f : Mor X X'} {g : Mor Y Y'} {v : Mor Z Z'}
    (a : i ≫ₐ g = f ≫ₐ j) (b : g ≫ₐ q = p ≫ₐ v) :
    ℓ.rk f + ℓ.rk v ≤ ℓ.rk g := by
  have r := ℓ.rk_seq_add g q
  rw [b, ℓ.rk_epic_seq h.epic] at r
  rw [← r, add_comm, ← ℓ.rk_seq_monic f k.monic]
  refine add_le_add le_rfl (ℓ.sb_mono (le_inf ?_ ?_))
  · rw [← a]; exact Mor.range_seq_le ..
  · rw [show q.ker = j.range from Sb.ext k.exact]; exact Mor.range_seq_le ..

namespace LForm

universe u
variable [GenericSeed.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {P Q R : FG C} {A B D : FB C}

theorem defect_le_restrict_project {i : Mor P Q} {p : Mor Q R}
    (h : ShortExactA i p) {L M : LForm Q} (k : L ≤ M) (d : ℝ) :
    defect k d ≤ defect (restrict_mono h.monic k) d + defect (project_mono h.epic k) d := by
  let a := (L.restrict h.monic).chart
  let c := (L.project h.epic).chart
  let a' := (M.restrict h.monic).chart
  let c' := (M.project h.epic).chart
  have hL := lift_short h (L.restrict_res h.monic) (L.project_proj h.epic) a L.chart c d
  have hM := lift_short h (M.restrict_res h.monic) (M.project_proj h.epic) a' M.chart c' d
  have r := (len C).rk_short hL hM (f := (win d).map (leMap a a' (restrict_mono h.monic k)))
    (g := (win d).map (leMap L.chart M.chart k))
    (v := (win d).map (leMap c c' (project_mono h.epic k)))
    (by
      rw [← AF.map_seq, ← AF.map_seq]
      exact congrArg (win d).map (Integral.lift_square _ _ _ _ _ _ _ _ (by simp)))
    (by
      rw [← AF.map_seq, ← AF.map_seq]
      exact congrArg (win d).map (Integral.lift_square _ _ _ _ _ _ _ _ (by simp)))
  have e := defect_add_rk k L.chart M.chart d
  rw [(len (FG C)).add h, mul_add] at e
  linarith only [r,e,defect_add_rk (restrict_mono h.monic k) a a' d,
    defect_add_rk (project_mono h.epic k) c c' d]

section
variable (f : Mor P Q) (L : LForm P) (M : LForm Q)

theorem wgap_pull_eq_push (d : ℝ) :
    wgap d L (pull f L M) = wgap d (push f L M) M := by
  rw [wgap_defect (pull_le _ _ _), wgap_defect (le_push _ _ _), defect_push_pull]

theorem egap_pull_eq_push :
    egap L (pull f L M) = egap (push f L M) M := by simp [egap,wgap_pull_eq_push]

theorem push_mono {L L' : LForm P} {M M' : LForm Q} (h : L ≤ L') (k : M ≤ M') :
    push f L M ≤ push f L' M' :=
  (push_le ..).mpr ⟨(integral_push f L' M').mono h le_rfl, k.trans (le_push _ _ _)⟩

theorem pull_mono {L L' : LForm P} {M M' : LForm Q} (h : L ≤ L') (k : M ≤ M') :
    pull f L M ≤ pull f L' M' :=
  (le_pull ..).mpr ⟨(pull_le _ _ _).trans h, (integral_pull f L M).mono le_rfl k⟩

theorem push_of_epi (h : f.Epic) :
    push f L M = L.project h ⊔ M :=
  eq_of_forall_ge_iff fun _ => by rw [push_le,sup_le_iff,project_le_iff]

theorem pull_of_mono (h : f.Monic) :
    pull f L M = L ⊓ M.restrict h :=
  eq_of_forall_le_iff fun _ => by rw [le_pull,le_inf_iff,le_restrict_iff]
end

theorem wgap_restrict {i : Mor P Q} (hi : i.Monic) (d : ℝ) (L M : LForm Q) :
    wgap d (L.restrict hi) (M.restrict hi) ≤ wgap d L M := by
  rw [← wgap_inf, ← pull_of_mono, wgap_pull_eq_push, ← wgap_sup d L]
  exact wgap_mono ((push_le ..).mpr
    ⟨(L.restrict_integral hi).mono le_rfl le_sup_left, le_sup_right⟩) le_rfl d

theorem wgap_project {p : Mor P Q} (hp : p.Epic) (d : ℝ) (L M : LForm P) :
    wgap d (L.project hp) (M.project hp) ≤ wgap d L M := by
  rw [← wgap_sup, ← push_of_epi, ← wgap_pull_eq_push, ← wgap_inf d L M]
  exact wgap_mono le_rfl ((le_pull ..).mpr
    ⟨inf_le_left, (M.project_integral hp).mono inf_le_right le_rfl⟩) d

theorem egap_restrict {i : Mor P Q} (hi : i.Monic) (L M : LForm Q) :
    egap (L.restrict hi) (M.restrict hi) ≤ egap L M :=
  iSup_mono fun _ => ENNReal.ofReal_le_ofReal (wgap_restrict ..)

theorem egap_project {p : Mor P Q} (hp : p.Epic) (L M : LForm P) :
    egap (L.project hp) (M.project hp) ≤ egap L M :=
  iSup_mono fun _ => ENNReal.ofReal_le_ofReal (wgap_project ..)

/-- The two intermediate constructions are ordered. -/
theorem push_le_pull {i : Mor P Q} {p : Mor Q R}
    (h : ShortExactA i p) {L M : LForm Q} (k : L ≤ M) :
    push i (M.restrict h.monic) L ≤ pull p M (L.project h.epic) := by
  rw [push_le, integral_to_pull, h.exact.seq_eq_zero, le_pull]
  exact ⟨⟨restrict_integral .., integral_zero ..⟩, k, project_integral ..⟩

theorem unique_of_restrict_project {i : Mor P Q} {p : Mor Q R}
    (h : ShortExactA i p) {L M : LForm Q} (k : L ≤ M)
    (a : L.restrict h.monic = M.restrict h.monic)
    (b : L.project h.epic = M.project h.epic) :
    L = M := by
  refine eq_of_defect_zero k fun d => le_antisymm ((defect_le_restrict_project h k d).trans ?_)
    (defect_nonneg ..)
  rw [← wgap_defect, ← wgap_defect]
  dsimp only
  rw [a,b,
    wgap_of_le le_rfl, wgap_of_le le_rfl, add_zero]

theorem push_eq_pull {i : Mor P Q} {p : Mor Q R}
    (h : ShortExactA i p) {L M : LForm Q} (k : L ≤ M) :
    push i (M.restrict h.monic) L = pull p M (L.project h.epic) := by
  apply unique_of_restrict_project h (push_le_pull h k)
  · refine le_antisymm (restrict_mono _ (push_le_pull h k)) ?_
    apply (restrict_mono _ (pull_le _ _ _)).trans
    exact (le_restrict_iff ..).mpr (integral_push _ _ _)
  · refine le_antisymm (project_mono _ (push_le_pull h k)) ?_
    apply le_trans _ (project_mono _ (le_push _ _ _))
    exact (project_le_iff ..).mpr (integral_pull _ _ _)

theorem egap_restrict_project {i : Mor P Q} {p : Mor Q R}
    (h : ShortExactA i p) {L M : LForm Q} (k : L ≤ M) :
    egap M L = egap (M.restrict h.monic) (L.restrict h.monic) +
      egap (M.project h.epic) (L.project h.epic) := by
  rw [← egap_inf (M.restrict _), ← egap_sup (M.project _),
    ← pull_of_mono, ← push_of_epi, egap_pull_eq_push, ← egap_pull_eq_push p,
    push_eq_pull h k, add_comm]
  apply egap_add _ (pull_le _ _ _)
  rw [← push_eq_pull h k]
  exact le_push _ _ _

theorem sum_sup (L L' : LForm P) (M M' : LForm Q) :
    (L ⊔ L').sum (M ⊔ M') = L.sum M ⊔ L'.sum M' :=
  eq_of_forall_ge_iff fun _ => by
    simp only [sup_le_iff, le_iff, integral_from_sum_iff, integral_sup_iff]
    tauto

theorem sum_inf (L L' : LForm P) (M M' : LForm Q) :
    (L ⊓ L').sum (M ⊓ M') = L.sum M ⊓ L'.sum M' :=
  eq_of_forall_le_iff fun _ => by
    simp only [le_inf_iff, le_iff, integral_to_sum_iff, integral_inf_iff]
    tauto

open bip

@[simp] theorem restrict_sum_inl (L : LForm P) (M : LForm Q) :
    (L.sum M).restrict (short_inl P Q).monic = L :=
  eq_of_forall_le_iff fun _ => by
    rw [le_restrict_iff, integral_to_sum_iff, inl_fst, inl_snd, and_iff_left (integral_zero ..),
      ← le_iff]

@[simp] theorem project_sum_snd (L : LForm P) (M : LForm Q) :
    (L.sum M).project (short_inl P Q).epic = M :=
  eq_of_forall_ge_iff fun _ => by
    rw [project_le_iff, integral_from_sum_iff, inr_snd, inl_snd,
      and_iff_right (integral_zero ..), ← le_iff]

theorem egap_sum (L L' : LForm P) (M M' : LForm Q) :
    egap (L.sum M) (L'.sum M') = egap L L' + egap M M' := by
  rw [← egap_inf (L.sum M), ← sum_inf,
    egap_restrict_project (short_inl P Q) (sum_mono inf_le_left inf_le_left)]
  simp

theorem egap_push (f : Mor P Q) (L L' : LForm P) (M M' : LForm Q) :
    egap (push f L M) (push f L' M') ≤ egap L L' + egap M M' := by
  rw [add_comm, ← egap_sum]
  exact egap_project _ _ _

theorem egap_pull (f : Mor P Q) (L L' : LForm P) (M M' : LForm Q) :
    egap (pull f L M) (pull f L' M') ≤ egap L L' + egap M M' := by
  rw [add_comm, ← egap_sum]
  exact egap_restrict _ _ _

end LForm
end OAI.NumberTheory.Langlands
