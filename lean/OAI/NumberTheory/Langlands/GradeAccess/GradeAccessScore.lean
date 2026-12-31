module

public import OAI.NumberTheory.Langlands.GradeAccess
public import OAI.NumberTheory.Langlands.RankSpan.RankSpanScore
public import OAI.Combinatorics.Langlands.GradeLimit.GradeVel

/-!
# Playing flags through an access
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GradeAccess

open Combinatorics.Langlands

open Filter

variable {I : Type*} {L : I → Type*} {M : Type*}
  [CompleteLattice M] [Ranked M] [CutOK M] (g : GradeAccess L M)

/-- Represent a raw flag, i.e. at each of its levels. -/
def Write (F : Score2 g.Raw) (H : Score2 M) : Prop :=
  ∀ t, g.write (F.ge t) (H.ge t)

def Ready (F : Score2 g.Raw) : Prop := ∃ H, g.Write F H

open scoped Classical in
/-- Represent, if possible. -/
def send (F : Score2 g.Raw) : Score2 M := if h : g.Ready F then h.choose else 0

section

variable [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]

/-- Raw velocity. -/
abbrev vel (d : ∀ i, Score2 (L i)) : Score2 g.Raw := GradeLimit.vel g.gut d

/-- Velocity representation in target, if possible. -/
def play (d : ∀ i, Score2 (L i)) : Score2 M := g.send (g.vel d)

end

variable {g} {F F' : Score2 g.Raw} {H H' : Score2 M}

theorem ready_iff (h : g.Sound) : g.Ready F ↔ ∀ t, g.Visible (F.ge t) := by
  constructor
  · rintro ⟨H, e⟩ t; exact ⟨_, e t⟩
  · intro hv
    obtain ⟨s, hs⟩ := h.modeled
    have hr : s.Ready F := s.ready (fun t => hs.visible_iff.mp (hv t))
    exact ⟨s.sendFlag F, fun t => (hs ..).mpr ⟨hr.visible _, (hr.ge t).symm⟩⟩

theorem Ready.write (h : g.Ready F) : g.Write F (g.send F) := by
  rw [send, dite_eq_left h]; exact h.choose_spec

omit [CutOK M] in
theorem Write.unique (hw : g.Write F H) (h : g.Sound) (hw' : g.Write F H') : H = H' :=
  Score2.ext (funext fun t => h.unique (hw t) (hw' t))

theorem Write.send (hw : g.Write F H) (h : g.Sound) : g.send F = H :=
  (Ready.write ⟨_, hw⟩).unique h hw

/-- Representing a flag pair amounts to representing a single flag in
the apex of a modeling span. -/
theorem Models.write_iff {s : RankSpan g.Raw M} (hs : g.Models s) :
    g.Write F H ↔ ∃ X : Score2 s.Mid, F = s.src.mapScore2 X ∧ H = s.dst.mapScore2 X := by
  constructor
  · intro hw
    have hr : s.Ready F := s.ready (fun t => ((hs ..).mp (hw t)).1)
    obtain ⟨X, rfl⟩ := hr
    exact ⟨_, rfl, hw.unique ⟨s, hs⟩ (fun t => hs.pair (X.ge t))⟩
  · rintro ⟨X, rfl, rfl⟩ t; exact hs.pair (X.ge t)

namespace Sound
variable (h : g.Sound)
include h

theorem law (hf : g.Write F H) : F.law = H.law := by
  obtain ⟨s, hs⟩ := h.modeled
  obtain ⟨X, rfl, rfl⟩ := hs.write_iff.mp hf
  simp

theorem pair (hf : g.Write F H) (hf' : g.Write F' H') :
    F.pair F' = H.pair H' := by
  obtain ⟨s, hs⟩ := h.modeled
  obtain ⟨X, rfl, rfl⟩ := hs.write_iff.mp hf
  obtain ⟨Y, rfl, rfl⟩ := hs.write_iff.mp hf'
  simp

theorem flag_dist (hf : g.Write F H) (hf' : g.Write F' H') :
    dist F F' = dist H H' := by
  obtain ⟨s, hs⟩ := h.modeled
  obtain ⟨X, rfl, rfl⟩ := hs.write_iff.mp hf
  obtain ⟨Y, rfl, rfl⟩ := hs.write_iff.mp hf'
  simp [Score2.dist_eq]

theorem add (hf : g.Write F H) (hf' : g.Write F' H') :
    g.Write (F + F') (H + H') := by
  obtain ⟨s, hs⟩ := h.modeled
  obtain ⟨X, rfl, rfl⟩ := hs.write_iff.mp hf
  obtain ⟨Y, rfl, rfl⟩ := hs.write_iff.mp hf'
  refine hs.write_iff.mpr ⟨X + Y, ?_, ?_⟩ <;>
    apply Score2.toScore_injective <;> simp

theorem scale (hf : g.Write F H) (r : ℝ) :
    g.Write (F.scale r) (H.scale r) := by
  obtain ⟨s, hs⟩ := h.modeled
  obtain ⟨X, rfl, rfl⟩ := hs.write_iff.mp hf
  refine hs.write_iff.mpr ⟨X.scale r, ?_, ?_⟩ <;>
    apply Score2.toScore_injective <;> simp

theorem zero : g.Write 0 0 := by
  obtain ⟨s, hs⟩ := h.modeled
  refine hs.write_iff.mpr ⟨0, ?_, ?_⟩ <;>
    apply Score2.toScore_injective <;> simp

end Sound

end OAI.NumberTheory.Langlands.GradeAccess
