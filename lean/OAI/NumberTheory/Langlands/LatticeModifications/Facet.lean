module

public import OAI.NumberTheory.Langlands.LatticeModifications.DiamondLength
public import OAI.CategoryTheory.Langlands.PrefArrow

/-!
# Putting diamonds back in wide bundle windows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands


open scoped Ac
open Depths

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]
  {A B : FB C} {W : ℝ}

/-- A diamond cut in the bundle product window. No width-dependent
change of window: the subobject stays in the W-window as h varies. -/
def facet (h : ℝ) (x : Sb (win W A)) (y : Sb (win W B)) :
    Sb (win W (A ⊗ₒ B)) :=
  (winComp W _ _).pull (diamond h x y)

variable (hw : 0 ≤ W) (h : ℝ)

lemma facet_iso (hw : 0 ≤ W) (A B : FB C) :
    (winComp W (win W A) (win W B)).IsIso :=
  winComp_iso_win_left hw A (killed_win ..)

include hw

lemma push_facet (x : Sb (win W A)) (y : Sb (win W B)) :
    (winComp W _ _).push (facet h x y) = diamond h x y :=
  (facet_iso hw A B).epic.push_pull _

omit hw in
lemma facet_le {x u : Sb (win W A)} {y v : Sb (win W B)}
    (hu : Killed h u.obj) (hv : Killed h v.obj) (hx : x ≤ u) (hy : y ≤ v) :
    facet h x y ≤ facet h u v :=
  Mor.pull_mono _ (diamond_mono hu hv hx hy)

lemma facet_width (x : Sb (win W A)) (y : Sb (win W B)) :
    facet W x y = x.tensor y := by
  rw [facet, diamond_eq (killed_win ..) (killed_win ..)]
  exact (facet_iso hw A B).monic.pull_push _

variable {h}

omit hw in
private lemma diamond_tau_left {x : Sb (win W A)} {y : Sb (win W B)}
    (hx : Killed h x.obj) (hy : Killed h y.obj) (s) :
    diamond h ((tau s _).push x) y = (tau s _).push (diamond h x y) := by
  rw [← diamond_braid _ _ hy hx, ← diamond_braid _ _ hy (killed_cut_push hx _),
    ← diamond_tau hy hx, ← Mor.seq_push, tau_nat, Mor.seq_push]

lemma facet_fee {s t : ℝ} (hh : 0 ≤ h) (hh' : h ≤ W) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (x : Sb (win W A)) (y : Sb (win W B)) :
    facet h ((tau (W-h+s) _).push x) ((tau (W-h+t) _).push y) =
      (tau (W-h+s+t) _).push (x.tensor y) := by
  have hr := sub_nonneg.mpr hh'
  apply (facet_iso hw A B).monic.push_injective
  have hx : Killed (h + (W-h)) x.obj := by rw [add_sub_cancel]; exact (killed_win ..).sub _
  have hy : Killed (h + (W-h)) y.obj := by rw [add_sub_cancel]; exact (killed_win ..).sub _
  have hx' := killed_cut_tau hh hr hx
  have hy' := killed_cut_tau hh hr hy
  rw [push_facet hw, tau_add hr hs, tau_add hr ht, Mor.seq_push, Mor.seq_push,
    ← diamond_tau (killed_cut_push hx' _) hy', diamond_tau_left hx' hy',
    ← diamond_lower hh hr hx hy, add_sub_cancel, diamond_eq (killed_win ..) (killed_win ..)]
  symm
  rw [← Mor.seq_push, tau_nat, Mor.seq_push, tau_add (add_nonneg hr hs) ht,
    tau_add hr hs, Mor.seq_push, Mor.seq_push]

lemma facet_sup_left {x u : Sb (win W A)} {y : Sb (win W B)}
    (hx : Killed h x.obj) (hu : Killed h u.obj) (hy : Killed h y.obj) :
    facet h (x ⊔ u) y = facet h x y ⊔ facet h u y := by
  apply (facet_iso hw A B).monic.push_injective
  rw [push_facet hw, Mor.push_sup, push_facet hw, push_facet hw, diamond_sup_left hx hu hy]

lemma facet_sup_right {x : Sb (win W A)} {y v : Sb (win W B)}
    (hx : Killed h x.obj) (hy : Killed h y.obj) (hv : Killed h v.obj) :
    facet h x (y ⊔ v) = facet h x y ⊔ facet h x v := by
  apply (facet_iso hw A B).monic.push_injective
  rw [push_facet hw, Mor.push_sup, push_facet hw, push_facet hw, diamond_sup_right hx hy hv]

lemma facet_bot_left {y : Sb (win W B)} (hy : Killed h y.obj) :
    facet h (⊥ : Sb (win W A)) y = ⊥ := by
  apply (facet_iso hw A B).monic.push_injective
  rw [Mor.push_bot, push_facet hw, diamond_formula (killed_cut_iff.mpr bot_le) hy,
    ← Mor.push_bot (K h (win W A)).incl, ((K ..).incl_monic).pull_push]
  simp

lemma facet_bot_right {x : Sb (win W A)} (hx : Killed h x.obj) :
    facet h x (⊥ : Sb (win W B)) = ⊥ := by
  apply (facet_iso hw A B).monic.push_injective
  rw [Mor.push_bot, push_facet hw, diamond_formula hx (killed_cut_iff.mpr bot_le),
    ← Mor.push_bot (K h (win W B)).incl, ((K ..).incl_monic).pull_push]
  simp

lemma facet_length (e : Eval C) {x : Sb (win W A)} {y : Sb (win W B)}
    (hh : 0 ≤ h) (hx : Killed h x.obj) (hy : Killed h y.obj) :
    (evlen e).sb (facet h x y) =
      ∫ t in (0:ℝ)..h, (evlen e).profile x.obj (h-t) * (evlen e).profile y.obj t := by
  rw [← diamond_length e hh hx hy, ← push_facet hw, (evlen e).sb_push_monic
    (facet_iso hw A B).monic]

end OAI.NumberTheory.Langlands.LatticeModifications
