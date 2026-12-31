module

public import OAI.NumberTheory.Langlands.RankedScoreGrid

/-!
# Families of scores sharing a grid

The index type needn't be finite (nor countable for existence).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Grid

open MeasureTheory Set

variable {L Ω ι κ : Type*} [CompleteLattice L] [Ranked L]
  [Preorder Ω] [MeasurableSpace Ω]

/-- A joint score grid on the canonical coordinate space. -/
def IsCogrid (G : Grid (ι → ℝ) L) (F : ι → Score L) : Prop :=
  ∀ i, G.Realizes (F i) (fun x => x i)

/-- Existence of a joint score grid. -/
def Cogrid (F : ι → Score L) : Prop :=
  ∃ G, IsCogrid G F

variable {F : ι → Score L}

theorem IsCogrid.unique [Countable ι] [CutOK L] {G H : Grid (ι → ℝ) L}
    (hg : IsCogrid G F) (hh : IsCogrid H F) : G = H := by
  refine ext_tests (fun p : ι × ℚ => {x | (p.2 : ℝ) ≤ x p.1})
    (fun p => (hg _).event_ge _) ?_ ?_
  · intro x y h i
    by_contra! he
    obtain ⟨q, hy, hx⟩ := exists_rat_btwn he
    exact hy.not_ge (h (i, q) hx.le)
  · exact fun p => ((hg _).cut_ge _).trans ((hh _).cut_ge _).symm

namespace Cogrid

/-- A joint grid. -/
def grid (h : Cogrid F) : Grid (ι → ℝ) L :=
  h.choose

theorem isCogrid (h : Cogrid F) : h.grid.IsCogrid F :=
  h.choose_spec

theorem realizes (h : Cogrid F) (i) : h.grid.Realizes (F i) (fun x => x i) :=
  h.isCogrid i

theorem of_realizes {G : Grid Ω L} {f : ι → Ω → ℝ}
    (h : ∀ i, G.Realizes (F i) (f i)) : Cogrid F := by
  refine ⟨G.map (fun x i => f i x) (measurable_pi_iff.mpr fun i => (h i).meas)
    (fun _ _ e i => (h i).mono e), fun i => ?_⟩
  exact (realizes_map_iff _ _ _ (measurable_pi_apply i) (fun _ _ e => by exact e i)).mpr (h i)

theorem comp (h : Cogrid F) (σ : κ → ι) : Cogrid (F ∘ σ) :=
  of_realizes fun i => h.realizes (σ i)

variable [CutOK L]

theorem of_isEmpty [IsEmpty ι] : Cogrid F :=
  of_realizes (G := (0 : Score L).grid) (f := fun _ => id) (fun i => isEmptyElim i)

theorem of_pair (A B : Score L) (h : ∀ i, F i = A ∨ F i = B) : Cogrid F := by
  have : ∀ i, ∃ f, (A.pairGrid B).Realizes (F i) f := by
    intro i
    rcases h i with e|e
    · rw [e]; exact ⟨_, A.realizes_fst B⟩
    · rw [e]; exact ⟨_, A.realizes_snd B⟩
  choose f hf using this
  exact of_realizes hf

end OAI.NumberTheory.Langlands.Grid.Cogrid
