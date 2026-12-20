module

public import OAI.NumberTheory.ShaFiniteness.Flags.CutAdd
import OAI.NumberTheory.HeckeWeil.AR.Panel

/-!
# Flags living on a complete sublattice
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR

variable {X : Type*} [Flags X]

/-- All upper cuts of the flag are in the sublattice. -/
def Lives (D : CompleteSublattice (Obj X)) (x : X) : Prop :=
  ∀ t, cut x t ∈ D

variable {D E : CompleteSublattice (Obj X)} {x y : X}

lemma Lives.mono (h : D ≤ E) (hx : Lives D x) : Lives E x :=
  fun t => h (hx t)

lemma lives_ind {U : Obj X} : Lives D (ind U) ↔ U ∈ D := by
  constructor
  · intro hx; simpa [cut_ind, not_le_of_gt (show (0 : ℝ) < 1 from zero_lt_one)] using hx 1
  · intro hx t; rw [cut_ind]
    split_ifs
    · exact D.top_mem
    · exact hx
    · exact D.bot_mem

lemma lives_zero (D : CompleteSublattice (Obj X)) : Lives D (0 : X) := by
  intro t
  rw [cut_zero]; split
  · exact D.top_mem
  · exact D.bot_mem

lemma Lives.shift (hx : Lives D x) (s : ℝ) : Lives D (shift x s) := by
  intro t
  rw [cut_shift]
  exact hx _

lemma lives_anchor (D : CompleteSublattice (Obj X)) (s : ℝ) : Lives D (anchor s : X) :=
  (lives_zero D).shift s

lemma Lives.dil (hx : Lives D x) (s : ℝ) : Lives D (dil s x) := by
  rcases le_or_gt s 0 with h | h
  · rw [dil_nonpos h]; exact lives_zero _
  intro t; rw [cut_dil h]; exact hx _

variable [CutTheory X]

lemma Lives.inf (hx : Lives D x) (hy : Lives D y) : Lives D (x ⊓ y) := by
  intro t; rw [cut_inf]
  exact D.inf_mem (hx t) (hy t)

lemma Lives.sup (hx : Lives D x) (hy : Lives D y) : Lives D (x ⊔ y) := by
  intro t; rw [cut_sup]
  exact D.sup_mem (hx t) (hy t)

lemma lives_closed (D : CompleteSublattice (Obj X)) : IsClosed {x : X | Lives D x} :=
  closed_supported D.isClosed

variable [ScoreTheory X]

lemma Lives.cadd (hx : Lives D x) (hy : Lives D y) : Lives D (cadd x y) := by
  intro t
  rw [cut_cadd]
  exact D.iInf_mem fun _ => D.iInf_mem fun _ => D.iSup_mem fun _ => D.inf_mem (hx _) (hy _)

lemma Lives.chord (hx : Lives D x) (hy : Lives D y) (t) : Lives D (chord x y t) := by
  rw [chord_eq_cadd]
  exact (hx.dil _).cadd (hy.dil _)

universe u
variable [FlagTheory.{u}] {L : Type u} [RankLat L]

lemma lives_indic {D : CompleteSublattice L} {U : L} : Lives D (indic U) ↔ U ∈ D :=
  lives_ind

lemma lives_closed_F (D : CompleteSublattice L) : IsClosed {x : F L | Lives D x} :=
  lives_closed (X := F L) D

end OAI.NumberTheory.ShaFiniteness
