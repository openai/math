module

public import OAI.NumberTheory.Transcendence.MumfordTate.Example.FieldDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.K.Hypotheses
import OAI.NumberTheory.Transcendence.MumfordTate.Example.Extension
import OAI.NumberTheory.Transcendence.MumfordTate.Example.Field

/-!
# The grading and disjointness statements for logarithms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Example
open Groups

section Sum
open RSys
variable {I : Type} [DecidableEq I] [Fintype I]
  {m : I → Type} [∀ i, DecidableEq (m i)] [∀ i, Fintype (m i)]
  (Z : ∀ i, HSys (m i))

lemma iSum_one (a : I) (h : ∀ i, i = a) :
    ∃ e, (iSum Z).reindex e = Z a := by
  have : IsEmpty {j // j ≠ a} := ⟨fun j => j.2 (h j)⟩
  refine ⟨(blockSplit m a).trans (Equiv.sumEmpty ..), ?_⟩
  rw [reindex_trans, iSum_split, reindex_sumEmpty]

lemma iSum_two (a b : I) (ne : b ≠ a) (h : ∀ i, i = a ∨ i = b) :
    (iSum Z).Isomorphic ((Z a).sum (Z b)) := by
  obtain ⟨e,he⟩ := iSum_one (fun j : {j // j ≠ a} => Z j) ⟨b,ne⟩
    (fun j => Subtype.ext ((h j).resolve_left j.2))
  have t := (iSum Z).isomorphic_reindex ((blockSplit m a).trans (.sumCongr (.refl _) e))
  rw [reindex_trans, iSum_split, reindex_sumCongr, reindex_refl, he] at t
  exact t

end Sum

open Matrix RSys
variable {ι : Type} [DecidableEq ι] [Fintype ι] (logs : ι → ℂ)

lemma grade_two : (system logs).WeightQuot id (-2) hTate := by
  have t := extension_shape logs
  refine ⟨⟨Unit⟩, hTate, inc ι, 1, t.mono, t.mono_inj, ?_, hTate.isHom_id, ?_, ?_⟩
  · rw [t.weight]; simp
  · intro x; exact ⟨x,one_mulVec x⟩
  · rw [t.weight]
    ext
    simp
    rw [← mulVec_zero (inc ι), t.mono_inj.eq_iff]

lemma grade_zero : (system logs).WeightQuot id 0 (trivialSys qbar HT ι) := by
  have t := extension_shape logs
  refine ⟨⟨Option ι⟩, system logs, 1, proj ι, (system logs).isHom_id, ?_, ?_,
    t.epi, t.epi_surj, ?_⟩
  · intro x y; simp
  · rw [t.weight]; simp
  · rw [t.weight]
    ext x
    simp
    exact t.exact_seq x

theorem isGrade : (system logs).IsGrade id (graded ι) := by
  let S : Finset ℤ := {-2,0}
  let a : S := ⟨-2,by simp [S]⟩
  let b : S := ⟨0,by simp [S]⟩
  have cases (w : S) : w = a ∨ w = b := by
    simpa only [Finset.mem_insert,Finset.mem_singleton, Subtype.ext_iff,a,b,S] using w.2
  let Z (w : S) : Σ m : FI, HSys m := if w.val = -2 then ⟨⟨Unit⟩, hTate⟩
    else ⟨⟨ι⟩, trivialSys qbar HT ι⟩
  refine ⟨S, fun w => (Z w).1, fun w => (Z w).2, ?_, ?_, ?_⟩
  · intro w
    rcases cases w with rfl|rfl
    · exact grade_two logs
    · exact grade_zero logs
  · exact (iSum_two (fun w => (Z w).2) a b (by simp [a,b]) cases).symm
  · intro w hw
    simp [S] at hw
    simp only [(extension_shape logs).weight, show (0 ≤ w - 1) ↔ (0 ≤ w) by omega,
      show (-2 ≤ w - 1) ↔ (-2 ≤ w) by omega]

lemma field_result_of_category [GradeTheory.{0}] [IntersectionTheory.{0}]
    {g : Pred qbar HT} (hg : g.HCategory) (hs : g (system logs))
    (hai : AlgebraicIndependent qbar (row logs)) :
    FieldResult (g.purePart id) logs :=
  field_result hg.hasIntersection hg.grade.pure_part (g.purePart_le id) hs
    (hg.grade.inf_grade hs (isGrade logs)) hai

end OAI.NumberTheory.Transcendence.MumfordTate.Example
