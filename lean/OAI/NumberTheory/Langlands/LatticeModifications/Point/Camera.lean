module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sense
public import OAI.NumberTheory.Langlands.BiproDefs
import OAI.NumberTheory.Langlands.BiproConcrete
import OAI.Combinatorics.Langlands.GapSup

/-!
# Joint cameras

A mask through every integral width. Aggressive sieve cuts intersect the generic
kernel with a winning smaller cut from the ordinary library.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point
open scoped Ac

structure Camera {C : Ac} (X : C) where
  stage : C
  mask : Mor X stage

namespace Camera

open CategoryTheory.Langlands Combinatorics.Langlands

section

variable {C : Ac} {X : C} {ι : Type*} [Fintype ι] (c : ι → Camera X)

instance : Inhabited (Camera X) := ⟨⟨X,0⟩⟩

def Shows (a b : Camera X) : Prop :=
  ∃ g : Mor a.stage b.stage, a.mask ≫ₐ g = b.mask

lemma Shows.refl (a : Camera X) : a.Shows a := ⟨_, Mor.seq_aid _⟩

lemma Shows.trans {a b d : Camera X} (u : a.Shows b) (v : b.Shows d) :
    a.Shows d := by
  obtain ⟨g,h⟩ := u
  obtain ⟨i,j⟩ := v
  exact ⟨g ≫ₐ i, by rw [← Mor.seq_assoc, h,j]⟩

def joint : Camera X := ⟨_,bipro.lift (fun i => (c i).mask)⟩

lemma plays (i) : (joint c).Shows (c i) := ⟨_,bipro.lift_proj ..⟩

variable {D : Ac} [Abel D] (F : AF C D)

lemma Shows.ker {a b : Camera X} (h : a.Shows b) :
    (F.map a.mask).ker ≤ (F.map b.mask).ker := by
  obtain ⟨g,r⟩ := h
  rw [← r,F.map_seq,Mor.ker_seq,← Mor.pull_bot]
  exact Mor.pull_mono _ bot_le

lemma ker_joint :
    (F.map (joint c).mask).ker = Finset.univ.inf (fun i => (F.map (c i).mask).ker) := by
  refine le_antisymm (Finset.le_inf (fun i _ => (plays c i).ker F)) ?_
  simp only [joint]
  rw [Mor.le_ker_iff]
  apply (F.biproIso (fun i => (c i).stage)).hom_monic.cancel.mp
  rw [Mor.seq_assoc, F.biproIso_lift,Mor.zero_seq]
  apply bipro.ext_in; intro i
  rw [Mor.seq_assoc,bipro.lift_proj,Mor.zero_seq]
  exact Mor.le_ker_iff.mp (Finset.inf_le (Finset.mem_univ i))

variable [Measured D]

lemma loss (a : Camera X) (s : Sb (F X)) :
    gap s (F.map a.mask).ker = rk ((F.map a.mask).push s) := by
  rw [← Mor.pull_bot,← Mor.gap_gc,gap,inf_bot_eq]
  rw [Sb.rk_bot,sub_zero]

lemma loss_joint (s : Sb (F X)) :
    rk ((F.map (joint c).mask).push s) ≤ ∑ i, rk ((F.map (c i).mask).push s) := by
  classical
  simp_rw [← loss]
  rw [ker_joint]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => rw [Finset.inf_empty,gap_eq_zero.mpr le_top,Finset.sum_empty]
  | insert i t h ih =>
    rw [Finset.inf_insert,Finset.sum_insert h]
    exact (gap_inf₂_right ..).trans (add_le_add le_rfl ih)

end

variable {C : Ac.{0}} [GenericSeed.{0}] [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {X : FB C} (a : Camera X)

abbrev cut := ((gen C).map a.mask).ker

abbrev push (t) := ((win t).map a.mask).push

def sieve (x : Sb (gen C X)) : Sieve X :=
  (Sieve.closed x).meet (Sieve.equationOf a.mask)

lemma guard (x y : Sb (gen C X)) (d) :
    gap (genRed d y) ((a.sieve x).screen d) ≤
      gap (genRed d y) (genRed d x) + rk (a.push d (genRed d y)) := by
  unfold push
  rw [← loss]
  exact gap_inf₂_right ..

lemma receipt (x : Sb (gen C X)) (d) :
    rk ((a.sieve x).screen d) = rk (genRed d x) - rk (a.push d (genRed d x)) := by
  unfold push
  rw [← loss,gap,sub_sub_cancel]
  rfl
