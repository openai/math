module

public import OAI.NumberTheory.Langlands.LatticeModifications.Facet
public import OAI.CategoryTheory.Langlands.ReductionTensor

/-!
# Diamond products of finite arrays
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands


open scoped Ac
open Depths

universe u
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]
  {A B : FB C} {W h : ℝ}

omit [Measured C] [LocalCore C] [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C] in
lemma killed_cut_finSup {ι : Type*} {x : ι → Sb (win W A)} {s : Finset ι}
    (hx : ∀ i ∈ s, Killed h (x i).obj) : Killed h (s.sup x).obj :=
  killed_cut_iff.mpr (Finset.sup_le fun i hi => killed_cut_iff.mp (hx i hi))

lemma facet_finSup_left (hw : 0 ≤ W) {ι : Type*} {x : ι → Sb (win W A)}
    {s : Finset ι} {y : Sb (win W B)}
    (hx : ∀ i ∈ s, Killed h (x i).obj) (hy : Killed h y.obj) :
    facet h (s.sup x) y = s.sup (fun i => facet h (x i) y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (facet_bot_left (A := A) hw hy)
  | @insert i s _ ih =>
    rw [Finset.forall_mem_insert] at hx
    rw [Finset.sup_insert, Finset.sup_insert, facet_sup_left hw hx.1 (killed_cut_finSup hx.2) hy,
      ih hx.2]

lemma facet_finSup_right (hw : 0 ≤ W) {ι : Type*} {y : ι → Sb (win W B)}
    {s : Finset ι} {x : Sb (win W A)}
    (hx : Killed h x.obj) (hy : ∀ i ∈ s, Killed h (y i).obj) :
    facet h x (s.sup y) = s.sup (fun i => facet h x (y i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (facet_bot_right (B := B) hw hx)
  | @insert i s _ ih =>
    rw [Finset.forall_mem_insert] at hy
    rw [Finset.sup_insert, Finset.sup_insert, facet_sup_right hw hx hy.1 (killed_cut_finSup hy.2),
      ih hy.2]

variable [GenericKit.{u}] [LengthComplete C]

omit [LocalCore C] [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C] in
lemma killed_genTail (hh : 0 ≤ h) (hw : h ≤ W) {r} (hr : r ≤ h)
    (S : Sb (gen C A)) : Killed h (genTail W r S).obj := by
  rw [genTail, show W-r = W-h+(h-r) by ring, tau_add (by linarith) (by linarith), Mor.seq_push]
  apply killed_cut_push
  apply killed_cut_tau hh (by linarith)
  rw [add_sub_cancel]
  exact (killed_win ..).sub _

lemma facet_genTail (hh : 0 ≤ h) (hw : h ≤ W) {r s} (hr : r ≤ h) (hs : s ≤ h)
    (S : Sb (gen C A)) (T : Sb (gen C B)) :
    facet h (genTail W r S) (genTail W s T) =
      genTail W (r+s-h) (S.tensor (Y := gen C B) T) := by
  erw [genTail, genTail, genTail, genRed_tensor]
  have z := facet_fee (hh.trans hw) hh hw (sub_nonneg.mpr hr) (sub_nonneg.mpr hs)
    (genRed W S) (genRed W T)
  rw [show W-h+(h-r)+(h-s) = W-(r+s-h) by ring,
      show W-h+(h-r) = W-r by ring, show W-h+(h-s) = W-s by ring] at z
  exact z

lemma facet_finSup_genTail {ι θ : Type*} (hh : 0 ≤ h) (hw : h ≤ W)
    {r : ι → ℝ} {s : θ → ℝ} {a : Finset ι} {b : Finset θ}
    (hr : ∀ i ∈ a, r i ≤ h) (hs : ∀ j ∈ b, s j ≤ h)
    (S : ι → Sb (gen C A)) (T : θ → Sb (gen C B)) :
    facet h (a.sup (fun i => genTail W (r i) (S i))) (b.sup (fun j => genTail W (s j) (T j))) =
      a.sup (fun i => b.sup (fun j => genTail W (r i+s j-h) ((S i).tensor (Y := gen C B) (T j)))) := by
  have h1 := fun i hi => killed_genTail hh hw (hr i hi) (S i)
  have h2 := fun j hj => killed_genTail hh hw (hs j hj) (T j)
  rw [facet_finSup_left (hh.trans hw) h1 (killed_cut_finSup h2)]
  refine Finset.sup_congr rfl fun i hi => ?_
  rw [facet_finSup_right (hh.trans hw) (h1 i hi) h2]
  exact Finset.sup_congr rfl fun j hj => facet_genTail hh hw (hr i hi) (hs j hj) _ _

end OAI.NumberTheory.Langlands.LatticeModifications
