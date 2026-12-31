module

public import OAI.NumberTheory.Langlands.GradeAccess.GradeAccessScore
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Kit
import OAI.NumberTheory.Langlands.RankStair.RankStairOpp

/-!
# Computing velocities via grade representatives
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GradeAccess.Valid

open Combinatorics.Langlands

open Filter MeasureTheory GaloisReciprocity Gr
open scoped _root_.Topology

variable {I : Type} {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
  [∀ i, CutOK (L i)] {M : Type} [CompleteLattice M] [Ranked M]
  {U : UFrame I}
  {g : GradeAccess L M} {n : I → ℕ} {c : ∀ i, RankStair (n i) (L i)}
  {D E : ∀ i, Score2 (L i)}

omit [CompleteLattice M] [Ranked M] in
private theorem approx (hD : Bins.Approx U D) (c : ∀ i, RankStair (n i) (L i)) :
    Bins.Approx U (fun i => (c i).grade.mapScore2 (D i)) := by
  intro ε hε
  obtain ⟨B, hb⟩ := hD ε hε
  use B
  filter_upwards [hb] with i ⟨F, hf, hd⟩
  refine ⟨_, ?_, ((c i).dist_grade_le _ _).trans_lt hd⟩
  constructor
  · simpa using (c i).grade.monotone_mapScore hf.1
  · simpa using (c i).grade.monotone_mapScore hf.2

variable [VelocityKit]

omit [CompleteLattice M] [Ranked M] in
theorem vel_rep {G : GradeLimit U n L 1 g.Raw}
    (he : G.cut = g.gut) (hD : Bins.Approx U D) :
    G.lim.Rep (fun i => (G.stair i).grade.mapScore2 (D i)) (g.vel D) := by
  obtain ⟨F, hF⟩ := (VelocityKit.rep G.lim).has (approx hD G.stair)
  have e : g.vel D = F := by
    apply GradeLimit.IsVel.vel_eq
    rw [← he]
    exact fun t => ⟨hF.hasScore.lower t, hF.hasScore.upper t⟩
  exact e.symm ▸ hF

variable (h : g.Valid U c 1)
include h

theorem tendsto_dist_vel (hD : Bins.Approx U D) (hE : Bins.Approx U E) :
    Tendsto (fun i => dist ((c i).grade.mapScore2 (D i)) ((c i).grade.mapScore2 (E i)))
      U.f (𝓝 (dist (g.vel D) (g.vel E))) := by
  obtain ⟨G, rfl, he⟩ := h.grader
  exact (VelocityKit.rep G.lim).dist (vel_rep he hD) (vel_rep he hE)

/-- Opposition compatible with a physical base Y survives grading whenever all
edges are cuts thereof. -/
theorem vel_safe (hD : Bins.Approx U D) (hE : Bins.Approx U E) {Y : ∀ i, Score2 (L i)}
    (hc : ∀ᶠ i in U.f, ∀ j, c i j = ⊥ ∨ c i j = ⊤ ∨ ∃ t, c i j = (Y i).ge t)
    (hy : ∀ᶠ i in U.f, D i + E i = 0 ∧ (D i).pair (Y i) + (E i).pair (Y i) = 0) :
    g.vel D + g.vel E = 0 := by
  obtain ⟨G, rfl, he⟩ := h.grader
  have hv := (VelocityKit.rep G.lim).add (vel_rep he hD) (vel_rep he hE)
  apply Score2.toScore_injective
  refine (hv.hasScore.congr ?_).unique G.lim.hasScore_zero
  filter_upwards [hc, hy] with i hci hi
  exact congrArg Score2.toScore ((G.stair i).grade_opp₂ hci hi.1 hi.2)

end OAI.NumberTheory.Langlands.GradeAccess.Valid
