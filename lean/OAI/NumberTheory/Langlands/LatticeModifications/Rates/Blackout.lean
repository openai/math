module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Resize
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.HazeTensor
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayTensor

/-!
# Blackout margin

Annihilation after kernel and grace delay. Used for coverage.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open scoped Ac
open Depths

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] {X Y : C}

/-- Through a width, masked containment certificate. -/
def Blackout (s K : Sb X) (l ε : ℝ) : Prop :=
  gap s (spend l ⊤ ⊔ K) ≤ ε

namespace Blackout

open CategoryTheory.Langlands

variable {s t K L : Sb X} {l l' ε δ : ℝ}

lemma free (h : l ≤ 0) (hε : 0 ≤ ε) : Blackout s K l ε := by
  simpa [Blackout,spend_nonpos h,gap]

lemma weakens (h : Blackout s K l ε) (hs : t ≤ s)
    (hk : K ≤ L) (hl : l' ≤ l) (he : ε ≤ δ) : Blackout t L l' δ :=
  (gap_mono_left hs _).trans ((gap_anti_right (sup_le_sup (spend_anti hl _) hk) s).trans (h.trans he))

lemma edit (h : Blackout s K l ε) (hs : gap t s ≤ δ) : Blackout t K l (δ+ε) :=
  (gap_triangle ..).trans (add_le_add hs h)

lemma fog (h : Blackout s K l ε) (hk : gap K L ≤ δ) : Blackout s L l (ε+δ) := by
  refine (gap_triangle ..).trans (add_le_add h (le_trans ?_ hk))
  rw [sup_comm _ K,gap_eq,sup_assoc,sup_left_idem, ← gap_eq]
  exact gap_anti_right le_sup_right _

lemma push (h : Blackout s K l ε) (f : Mor X Y) : Blackout (f.push s) (f.push K) l ε := by
  refine (gap_anti_right ?_ _).trans ((f.gap_push ..).trans h)
  rw [Mor.push_sup,push_spend]
  exact sup_le_sup (spend_mono _ le_top) le_rfl

lemma err (h : Blackout s K l ε) : 0 ≤ ε :=
  (gap_nonneg ..).trans h

lemma floor (h : Blackout s K l ε) : Blackout s K (max l 0) ε := by
  rcases le_total l 0 with e | e
  · rw [max_eq_right e]; exact .free le_rfl h.err
  rwa [max_eq_left e]

lemma clip (h : Blackout s K l ε) :
    gap s (s ⊓ (spend l ⊤ ⊔ K)) ≤ ε := by
  rw [gap, inf_left_idem]
  exact h

variable {H : ℝ}

/-- If a map's kernel is modeled by the inverse image of a known
kernel, coverage after map. -/
lemma seals {A : FB C} (hy : Killed H Y) (f : Mor X Y)
    (g : Mor X (win H A)) (L : Sb Y)
    (k : f.pull L ≤ g.ker) (h : Blackout (f.push s) L l ε) :
    Sealed (g.push s) l ε := by
  rcases le_total l 0 with hl | hl
  · exact .free hl h.err
  have kill : spend (H-l) (spend l (⊤ : Sb Y)) = ⊥ := by
    rcases le_total l H with e|e
    · rw [← spend_add (sub_nonneg.mpr e) hl, sub_add_cancel, spend_killed hy]
    rw [spend_killed (hy.mono e),spend_bot]
  have c := ((tau (H-l) Y).gap_push ..).trans h
  rw [Mor.push_sup, show (tau (H-l) Y).push (spend l ⊤) = ⊥ from kill,bot_sup_eq] at c
  change gap (spend (H-l) (f.push s)) (spend (H-l) L) ≤ ε at c
  rw [Sealed, spend_win _ _ hl, ← Mor.pull_bot, ← Mor.gap_gc]
  change gap (spend (H-l) (g.push s)) ⊥ ≤ ε
  rw [← push_spend,g.gap_gc,g.pull_bot]
  refine (gap_anti_right k _).trans ?_
  rw [← f.gap_gc,push_spend]
  exact (gap_anti_right (spend_le ..) _).trans c

variable [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]

lemma tensor {A B : FB C} {s K : Sb (win H A)} {v L : Sb (win H B)} {m n : ℝ}
    (h : Blackout s K l ε) (g : Blackout v L l' δ)
    (hs : thick s ≤ m) (hv : thick v ≤ n) :
    Blackout (s.tensor v) (screens K L) (l+l') (ε*n + m*δ) := by
  let r := s ⊓ (spend (max l 0) ⊤ ⊔ K)
  refine (gap_triangle _ (r.tensor v) _).trans (add_le_add ?_ ?_)
  · exact (gap_tensor _ _ v (killed_win ..)).trans
      (mul_le_mul h.floor.clip hv (thick_nonneg _) h.err)
  refine (gap_anti_right ?_ _).trans ((gap_tensor_right r _ _ (killed_win ..)).trans
    (mul_le_mul ((thick_mono inf_le_left).trans hs) g.floor.clip (gap_nonneg ..)
      ((thick_nonneg _).trans hs)))
  apply le_trans (Sb.tensor_mono (show r ≤ _ from inf_le_right) inf_le_right)
  rw [Sb.sup_tensor,Sb.tensor_sup, tensor_spend_left, tensor_spend_right,
    Sb.top_tensor_top, ← spend_add (le_max_right ..) (le_max_right ..)]
  exact sup_le (sup_le
    ((spend_anti (add_le_add (le_max_left ..) (le_max_left ..)) _).trans le_sup_left)
    (((Sb.tensor_mono le_top le_rfl).trans (le_sup_right (a := K.tensor ⊤))).trans le_sup_right))
    (((Sb.tensor_mono le_rfl le_top).trans le_sup_left).trans le_sup_right)

end Blackout

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
