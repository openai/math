module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Vault.VaultLow

import OAI.NumberTheory.Langlands.LatticeModifications.VocalLaws
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.Combinatorics.Langlands.GapSup

/-!
# Security against detectors by a coat

At each color coat we may isolate the color and the free bank, the
remaining colors being spectators. Having a width-window cut in
the free bank with little loss, we can jointly use them to clean the
samples. Thus it suffices to show:

* The coat kills the product cylinder of this free cut and a color one;
* Actual bank kernel lies under this color cut with little leakage.

This file assembles the criterion; and proves the fee-integrality test
for killing above a score plane.
-/

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands Combinatorics.Langlands Geometry.Langlands

open scoped Ac
open Lab Bays

variable [GenericKit.{0}] [VelocityKit.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  {K : LabelKit} {A : RateAtlas K} {p : Nat.Primes}
variable {m : Micro} {B : ℝ} {Leg : Type} [Fintype Leg] {c : ClockData Leg}
  {h : Chassis c}

variable [BT.AptAPI.{0}] {v : Vocalist A p C}

lemma high_shift_kill {X Y : FB C} (f : Mor X Y) {H : ℝ} (hh : 0 ≤ H)
    (h : CForm.Integral (shift (0 : (LForm.base X).Cell) H).val
      (Finish.mk (LForm.base Y)) ((gen C).map f)) :
    (win H).map f = 0 := by
  have z : CForm.Integral (Finish.mk (LForm.base X))
      (Finish.mk (LForm.base Y)) ((gen C).map f) :=
    (CForm.integral_mk _ _ _).mpr (LForm.integral_gen _)
  have w : (Portrait.base X).lift (Portrait.base Y) z = f := by
    rw [Portrait.lift_eq]
    exact (Mor.seq_aid _).trans (Mor.aid_seq _).symm
  rw [← w,← Portrait.inc_lift _ ((Portrait.base X).shift H) _ (le_shift _ hh) z h,
    Portrait.inc_shift _ hh, AF.map_seq, show (win H).map (tau H X) = tau H _ from rfl,
    killed_iff_tau.mp (killed_win ..),Mor.zero_seq]

lemma Admits.kill {L : Lab K} {Y : FB C} (hv : v.Valid)
    {x : Echo v.geo L} {s : v.vox.cuts L} {f : Mor (v.rep.wire L) Y}
    {H c d : ℝ} (hh : 0 < H)
    (h : ∀ t, 0 < t → Admits v f (x.point t) (t*c))
    (hs : s ≤ (v.vox.score x).ge d) (hc : c < d) :
    genRed H s ≤ ((win H).map f).ker := by
  let t := H/(d-c)
  have ht : 0 < t := div_pos hh (sub_pos.mpr hc)
  obtain ⟨X,_,i,_,w,rfl⟩ := gen_lift_cut s
  rw [genRed_range w.mono,Mor.range_le_ker_iff,← AF.map_seq]
  apply high_shift_kill _ hh.le
  rw [AF.map_seq]
  refine CForm.Integral.seq ?_ (h t ht)
  rw [← CForm.integral_eshift (t*c), ← EBT.Cell.val_shift, ← EBT.Cell.val_shift,
    shift_shift,shift_shift,neg_add_cancel,shift_zero,
    show H+t*c = t*d by linarith only [show t*(d-c) = H from div_mul_cancel₀ H (sub_pos.mpr hc).ne'],
    ← x.dir_ray ht.le,← hv.vocal.advance]
  refine ((CForm.integral_eshift (t*d)).mpr ?_).to_advance ?_
  · rw [hv.vocal.cold]
    exact (CForm.integral_mk _ _ _).mpr (LForm.integral_gen _)
  · rw [Score2.toScore_scale,Score.ge_scale _ ht,mul_div_cancel_left₀ _ ht.ne']
    exact hs

namespace Vault

variable {r : Vault A h m B}

/-- Protection, by cuts on one color and free. -/
def Shield (r : Vault A h m B) (v : Vocalist A p C) (a : Arcade m B)
    (f : Registrar (v.rep.wire r.work)) (k : r.M.Cuts v.vox) (i : r.g.Color) :=
  ∃ s : PartsCut v.rep r.bank,
    (∀ j, j ≠ i → s (some j) = ⊤) ∧
    f.Veil a.H (mat v.rep r.bank s) ∧
    gap (genRed a.H (k i)) (genRed a.H (s (some i))) ≤ a.dust * r.credit v (some i) ∧
    ∀ x, r.Test v x → gap (genRed a.H (r.slips v x none)) (genRed a.H (s none)) ≤
      a.dust * r.credit v none

open Classical

abbrev SplitLeft (r : Vault A h m B) (v : Vocalist A p C) :=
  sash v.rep r.bank none

private lemma as_pair (s : PartsCut v.rep r.bank) {i : r.g.Color}
    (hs : ∀ j, j ≠ i → s (some j) = ⊤) :
    mat v.rep r.bank s =
      (r.SplitLeft v).box (s none) (cyl v.rep (wing r.bank none) ⟨some i,by simp⟩ (s (some i))) := by
  rw [mat_peel _ _ _ none,cyl]
  unfold SplitLeft
  congr 2
  funext j
  by_cases e : j = ⟨some i,by simp⟩
  · subst j
    rw [clip_self]
  rw [clip_ne (h := e)]
  rcases j with ⟨_|j,ne⟩
  · exact False.elim (ne rfl)
  exact hs j (by rintro rfl; exact e rfl)

end Vault

omit [BT.AptAPI] [GenericKit] [VelocityKit] in
lemma gap_inf_cost {α : Type*} [Lattice α] [OrderTop α] [Ranked α] {ι : Type*}
    (I : Finset ι) (x : α) (s : ι → α) :
    gap x (I.inf s) ≤ ∑ i ∈ I, gap x (s i) := by
  induction I using Finset.cons_induction with
  | empty =>
    rw [Finset.inf_empty,Finset.sum_empty]
    exact gap_nonpos.mpr le_top
  | cons _ _ _ ih =>
    rw [Finset.inf_cons,Finset.sum_cons]
    exact (gap_inf₂_right ..).trans (add_le_add le_rfl ih)

namespace Vault

open Classical

variable {r : Vault A h m B} {a : Arcade m B} {ι : Type} [Fintype ι]
  {x : ι → r.w.Songs h p} {f : Registrar (v.rep.wire r.work)} {k : r.M.Cuts v.vox}

/-- Local shielding at every color suffices. -/
theorem Valid.secure (h : r.Valid v) (hx : ∀ i, r.Test v (x i))
    (z : ∀ i, r.Shield v a f k i) :
    f.Secure a.H (fun i => r.cache v (x i)) (r.screen v k) (r.purse v a) := by
  choose s ht hk hp hg using z
  let l : PartsCut v.rep r.bank := r.M.allCuts v fun i => s i (some i)
  let J (i : r.Index) := i.elim ⊤ (fun i => s i none)
  let J' i := genRed a.H (J i)
  let U := Finset.univ.inf J'
  refine ⟨_,(r.SplitLeft v).roof U,h.pardons hx (l := l) hp, ?_, ?_⟩
  · rw [curtain_peel _ _ _ none, show l none = ⊥ from rfl, Sash.bot_blind]
    let W (i : PivotTail (none : r.Index)) := cyl v.rep (wing r.bank none) i (l i)
    refine Sash.protect _ U (fun i => J i.val) W Finset.univ
      (fun i _ => Finset.inf_le (f := J') (Finset.mem_univ i.val)) (red_curtain ..) ?_
    rintro ⟨_|i,ne⟩ _
    · exact False.elim (ne rfl)
    have q := hk i
    rw [as_pair (s i) (ht i)] at q
    exact q
  · intro j
    have g (i : r.Index) : gap (genRed a.H (r.slips v (x j) none)) (J' i) ≤
        a.dust * r.credit v none := by
      cases i with
      | none =>
        rw [show J' none = ⊤ from genRed_top _]
        exact (gap_nonpos.mpr le_top).trans (by positivity)
      | some i => exact hg i _ (hx j)
    have g' := (gap_inf_cost Finset.univ _ J').trans (Finset.sum_le_sum fun i _ => g i)
    rw [← Finset.sum_mul] at g'
    simp only [cache]
    rw [mat_peel _ _ _ none]
    refine (Sash.gap_roof ..).trans (le_trans ?_ (h.cover_dust a))
    rw [Fintype.prod_eq_mul_prod_subtype_ne (r.credit v) none, ← mul_assoc]
    exact mul_le_mul g' (mat_le _ _ h.simple fun i => h.slips (hx j) i)
      ((len _).sb_nonneg _) (by positivity)

end Vault
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
