module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.ShowTensor

import OAI.NumberTheory.Langlands.Length.Sec
import OAI.NumberTheory.Langlands.Length.WinProfile
import OAI.NumberTheory.Langlands.CoreBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayTensor
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayDeliver
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayCompose
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.Combinatorics.Langlands.GapSup

/-!
# Both margins

Visibility and containment with an additive absolute error.
-/

@[expose] public section
noncomputable section

open OAI.Combinatorics.Langlands

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] [TauDepth C] [Measured C]
variable {X Y : C} {H m m' l l' u u' ε ε' : ℝ}

/-- Lower margin at least `l`. -/
def Sealed (s : Sb X) (l ε : ℝ) : Prop :=
  gap s (spend l ⊤) ≤ ε

/-- Sample with certified margin and error (visibility and containment). -/
structure Invoice (H : ℝ) (s : Sb X) (m l u ε : ℝ) : Prop extends Exhibit H s m u ε where
  contain : Sealed s l ε

variable {s s' : Sb X}

theorem Sealed.free (hl : l ≤ 0) (he : 0 ≤ ε) : Sealed s l ε := by
  rw [Sealed, spend_nonpos hl]
  simpa [gap] using he

theorem Sealed.weaken (h : Sealed s l ε) (hl : l' ≤ l) (he : ε ≤ ε') :
    Sealed s l' ε' :=
  (gap_anti_right (spend_anti hl _) s).trans (h.trans he)

theorem Sealed.err (h : Sealed s l ε) : 0 ≤ ε :=
  (gap_nonneg ..).trans h

theorem Sealed.edit (h : Sealed s l ε) (hs : gap s' s ≤ ε') :
    Sealed s' l (ε + ε') :=
  (gap_triangle s' s _).trans ((add_le_add hs h).trans_eq (add_comm ..))

theorem Sealed.sub (h : Sealed s l ε) (hs : s' ≤ s) :
    Sealed s' l ε :=
  (gap_mono_left hs _).trans h

theorem Sealed.push (h : Sealed s l ε) (f : Mor X Y) :
    Sealed (f.push s) l ε := by
  refine (gap_anti_right ?_ _).trans ((f.gap_push ..).trans h)
  rw [push_spend]
  exact spend_mono _ le_top

theorem Sealed.clip (h : Sealed s l ε) :
    gap s (s ⊓ spend l ⊤) ≤ ε := by
  rw [gap, inf_left_idem]
  exact h

theorem Invoice.edit (h : Invoice H s m l u ε) (cap : thick s' ≤ m)
    (hs : gap s s' ≤ ε') (hs' : gap s' s ≤ ε') :
    Invoice H s' m l u (ε+ε') :=
  ⟨h.toExhibit.edit cap hs, h.contain.edit hs'⟩

variable [LocalCore C]

theorem Invoice.weaken (h : Invoice H s m l u ε) (hl : l' ≤ l)
    (hu : u ≤ u') (he : ε ≤ ε') : Invoice H s m l' u' ε' :=
  ⟨h.toExhibit.weaken hu he, h.contain.weaken hl he⟩

theorem Invoice.inherit {f : Mor X Y} (hx : Depths.Killed H X)
    (h : Exhibit H s m u ε)
    (hs : s ≤ s') (cap : thick s' ≤ m')
    (h' : Invoice H (f.push s') m' l u' ε') :
    Invoice H (f.push s) m l (u+u') (ε+ε') :=
  ⟨h.inherit hx hs cap h'.toExhibit,
    (h'.contain.sub (f.push_mono hs)).weaken le_rfl (le_add_of_nonneg_left h.err)⟩

omit [LocalCore C] in
theorem Sealed.floor (h : Sealed s l ε) : Sealed s (max l 0) ε := by
  rcases le_total l 0 with hl | hl
  · rw [max_eq_right hl]
    exact .free le_rfl h.err
  · rwa [max_eq_left hl]

section

variable [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
variable {A B : FB C}

theorem gap_tensor_right (s : Sb X) (r v : Sb (win H B)) (hx : Depths.Killed H X) :
    gap (s.tensor r) (s.tensor v) ≤ thick s * gap r v := by
  rw [← Sb.braid_push_tensor r s, ← Sb.braid_push_tensor v s, mul_comm]
  exact (Mor.gap_push ..).trans (gap_tensor _ _ _ hx)

variable {s : Sb (win H A)} {r : Sb (win H B)}

theorem Sealed.tensor (h : Sealed s l ε) (hr : Sealed r l' ε')
    (hs : thick s ≤ m) (hr' : thick r ≤ m') :
    Sealed (s.tensor r) (l+l') (ε*m' + m*ε') := by
  have a := (gap_tensor _ _ r (killed_win H B)).trans
    (mul_le_mul h.floor.clip hr' (thick_nonneg r) h.err)
  let v := s ⊓ spend (max l 0) ⊤
  have b := (gap_tensor_right v r _ (killed_win H A)).trans
    (mul_le_mul ((thick_mono inf_le_left).trans hs) hr.floor.clip (gap_nonneg ..)
      ((thick_nonneg _).trans hs))
  refine (gap_triangle _ _ _).trans (add_le_add a
    ((gap_anti_right ?_ _).trans b))
  exact le_trans ((tensor_spent (le_max_right ..) (le_max_right ..) s r).trans inf_le_right)
    (spend_anti (add_le_add (le_max_left ..) (le_max_left ..)) _)

theorem Invoice.tensor (h : Invoice H s m l u ε)
    (hr : Invoice H r m' l' u' ε') :
    Invoice H (s.tensor r) (m*m') (l+l') (u+u') (ε*m' + m*ε') :=
  ⟨h.toExhibit.tensor hr.toExhibit, h.contain.tensor hr.contain h.cap hr.cap⟩

omit [Subsingleton (Eval C)] in
private theorem backed (s : Sb (win H A)) (r : Sb (win H B)) (t : ℝ) :
    (s ⊓ spend t ⊤).tensor r ≤
      (⊤ : Sb (win H A)).tensor (spend t r) := by
  rw [tensor_spend_right, ← tensor_spend_left]
  exact Sb.tensor_mono inf_le_right le_rfl

variable {ι : Type*}

private theorem display_array {u : ι → ℝ} {s : ι → Sb (win H A)}
    (h : ∀ i, Exhibit H (s i) m (u i) ε)
    (r : ι → Sb (win H B)) (v : Sb (win H B)) (I : Finset ι) :
    m * gap (I.sup fun i => spend (u i) (r i)) v ≤
      gap (I.sup fun i => (s i ⊓ spend (u i) ⊤).tensor (r i))
        ((⊤ : Sb (win H A)).tensor v) + ε * ∑ i ∈ I, thick (r i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [gap_bot_left]
  | insert i I hi ih =>
      rw [Finset.sup_insert, Finset.sup_insert, Finset.sum_insert hi, gap_chain, gap_chain,
        mul_add, mul_add ε, add_add_add_comm (gap _ _)]
      refine add_le_add ?_ ih
      refine ((h i).clip.display (killed_win ..) _ _).trans
        (add_le_add (gap_anti_right ?_ _) le_rfl)
      rw [Sb.tensor_sup, tensor_fin_sup]
      exact sup_le_sup (Finset.sup_mono_fun (fun i _ => backed ..)) le_rfl

theorem pays_of_invoice [Fintype ι] {l u : ι → ℝ} {s : ι → Sb (win H A)}
    (h : ∀ i, Invoice H (s i) m (l i) (u i) ε) :
    Pays H s m l u ε := by
  intro B r r'
  rw [Finset.sum_add_distrib, mul_add, ← add_assoc]
  refine (display_array (fun i => (h i).toExhibit) _ _ _).trans (add_le_add ?_ le_rfl)
  refine (gap_triangle ..).trans (add_le_add (gap_mono_left
    (Finset.sup_mono_fun fun i _ => Sb.tensor_mono inf_le_left le_rfl) _) ?_)
  rw [tensor_fin_sup]
  refine (gap_anti_right ?_ _).trans (array_cost (fun i => (h i).contain.clip) _)
  exact Finset.sup_mono_fun (fun i _ => backed ..)

end

variable {A : FB C}

omit [LocalCore C] in
private theorem through_top (X : C) (t : ℝ) :
    through (⊤ : Sb X) t = (len C).h X t := by
  rw [through,gap,top_inf_eq,spend,Mor.push_top,tau_range,Sb.rk_eq,
    Sb.rk_eq,Length.sb_D,Length.sb_top,sub_sub_cancel]

/-- A residue image lower bound guarantees delivery. -/
theorem length_of_residue (D : Sb (win H A)) (hu : 0 ≤ u) (hp : u ≤ H) :
    (len C (win 1 A) - (len C).profile D.quot 0) * (H-u) ≤ rk (spend u D) := by
  let t := H-u
  have ht : 0 ≤ t := sub_nonneg.mpr hp
  have hp' : t ≤ H := sub_le_self H hu
  have a : rk (spend u D) = gap D (spend t ⊤) := by
    have h := (tau u (win H A)).gap_gc D ⊥
    rw [gap_eq, sup_bot_eq,Sb.rk_bot,sub_zero,Mor.pull_bot] at h
    rw [spend_win _ _ ht, show H-t = u by unfold t; ring]
    exact h
  have b := D.proj.gap_gc ⊤ (D.proj.push (spend t ⊤))
  rw [Mor.pull_push, D.ker_proj,sup_comm, push_spend, Mor.push_top,
    D.proj_epic.range, ← through, through_top] at b
  have c := (len C).h_le_profile_mul D.quot t
  rw [max_eq_left ht] at c
  have d : gap (⊤ : Sb (win H A)) (spend t ⊤) = t * len C (win 1 A) := by
    rw [← through, through_top, Length.h_win, min_eq_left hp', max_eq_left ht]
  rw [gap_eq,top_sup_eq] at d
  rw [gap_eq,top_sup_eq] at b
  rw [a,gap_eq]
  linarith only [b,c,d]

theorem exhibit_of_residue {s : Sb (win H A)} (hu : 0 ≤ u) (cap : thick s ≤ m)
    (D : Sb (win H A)) {d : ℝ}
    (deliver : gap (spend u D) s ≤ ε)
    (residue : m ≤ len C (win 1 A) - (len C).profile D.quot 0 + d)
    (hd : 0 ≤ d) (hH : 0 ≤ H) :
    Exhibit H s m u (ε + d*H) := by
  refine exhibit_of_pos hu cap (add_nonneg ((gap_nonneg ..).trans deliver)
    (mul_nonneg hd hH)) fun hp ↦ ?_
  have h := through_gap (spend u D) s (H-u)
  rw [through_spend _ hu, inf_eq_left.mpr (spend_mono _ le_top)] at h
  linarith only [deliver,h,length_of_residue D hu hp.le,mul_nonneg hd hu,
    mul_le_mul_of_nonneg_right residue (sub_nonneg.mpr hp.le)]

end OAI.NumberTheory.Langlands.LatticeModifications.Rates

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open scoped Ac
open Depths

variable {C : Ac} [Abel C] [TauDepth C] [Measured C]
variable {X Y : C} {H p ε : ℝ}

/-- If sealed at price p, an offer through height p at most
has little gap outside the kernel. -/
theorem Sealed.reserve {s : Sb X} (hy : Killed H Y)
    (f : Mor X Y) (h : Sealed (f.push s) p ε) :
    gap (spend (H-p) s) f.ker ≤ ε := by
  have k : spend (H-p) (spend (max p 0) (⊤ : Sb Y)) = ⊥ := by
    rcases le_total p H with hp | hp
    · rw [← spend_add (sub_nonneg.mpr hp) (le_max_right ..)]
      exact spend_killed (hy.mono (by linarith [le_max_left p 0])) _
    · rw [spend_killed (hy.mono (hp.trans (le_max_left ..))), spend_bot]
  rw [← f.pull_bot, ← f.gap_gc, push_spend, ← k]
  exact ((tau (H-p) Y).gap_push ..).trans h.floor

variable [LocalCore C] {B : FB C}
variable {ι : Type*}

/-- Gain for offers through height `p+h`. -/
theorem gain_reserve (f : Mor X (win H B)) (s : ι → Sb X) (D : ι → Sb (win H B))
    (p ε : ι → ℝ) (I : Finset ι)
    {h : ℝ} (hn : 0 ≤ h) (hh : h ≤ H)
    (hp : ∀ i ∈ I, 0 ≤ p i ∧ p i+h ≤ H)
    (hd : ∀ i ∈ I, gap (spend (p i) (D i)) (f.push (s i)) ≤ ε i) :
    (len C (win 1 B) - (len C).profile (I.sup D).quot 0) * h ≤
      gap (I.sup fun i => spend (H-(p i+h)) (s i)) f.ker + ∑ i ∈ I, ε i := by
  have g := length_of_residue (I.sup D) (sub_nonneg.mpr hh) (sub_le_self H hn)
  rw [sub_sub_cancel] at g
  apply g.trans
  rw [← f.pull_bot, ← f.gap_gc]
  rw [spend_sup,push_fin_sup]
  have tri (v w : Sb (win H B)) : rk v ≤ gap w ⊥ + gap v w := by
    simpa [gap_eq, Sb.rk_bot, add_comm] using gap_triangle v w ⊥
  refine (tri _ _).trans (add_le_add le_rfl ((gap_sup ..).trans (Finset.sum_le_sum ?_)))
  intro i hi
  rw [show H-h = H-(p i+h) + p i by ring, push_spend,
    spend_add (sub_nonneg.mpr (hp i hi).2) (hp i hi).1]
  exact ((tau _ _).gap_push ..).trans (hd i hi)

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
