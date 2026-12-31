module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon.Burn
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Program.Test
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.TesterCore
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Candidate
import OAI.NumberTheory.Langlands.LatticeModifications.Test.Suffix

/-!
# Discharging a burn certificate
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon

open Supply Filter
open scoped Ac Topology

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {e : Edict M D ι} {n : ℕ}

open DG _root_.CategoryTheory Limits

private lemma split_error {C D : Type} [Category C] [Category D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] {x y : C} (f : x ⟶ y) (g : y ⟶ x)
    (l : f ≫ g = 𝟙 _)
    (r : g ≫ f = 𝟙 _ ∨ ∃ (z : C) (a : y ⟶ z) (b : z ⟶ y),
      IsZero (F.obj z) ∧ g ≫ f + a ≫ b = 𝟙 y) :
    IsIso (F.map f) := by
  refine ⟨F.map g, ?_, ?_⟩
  · rw [← F.map_comp, l, F.map_id]
  · rcases r with r | ⟨z,a,b,h,r⟩
    · rw [← F.map_comp, r, F.map_id]
    · have e := congrArg (fun k => F.map k) r
      rw [F.map_add, F.map_comp, F.map_comp, F.map_id,
        h.eq_of_src (F.map b) 0, comp_zero, add_zero] at e
      exact e

variable [RoofLaw]

private lemma trim_iso (p q : e.program.Packet)
    {f} (t : Trim e p.val q.val f) :
    IsIso (e.program.test.gen.map (e.program.arrow p q f)) := by
  obtain ⟨g,go,l,r⟩ := t.inverse
  let F : e.program.Packet ⥤ e.program.test.T.Obj := e.program.test.gen
  have : F.Additive := inferInstanceAs e.program.test.gen.Additive
  refine split_error (C := e.program.Packet) F _
    (e.program.arrow q p g) ?_ ?_
  · rw [e.program.arrow_comp t.go go, e.program.arrow_congr _ _ l, e.program.arrow_id]
  · rcases r with r|⟨z,a,b,ok,-,zero,ag,bg,r⟩
    · left
      rw [e.program.arrow_comp go t.go, e.program.arrow_congr _ _ r, e.program.arrow_id]
    · let u : e.program.Packet := ⟨z,ok⟩
      refine .inr ⟨u, e.program.arrow q u a, e.program.arrow u q b,
        e.loom.zero_of_rank u zero, ?_⟩
      rw [e.program.arrow_comp go t.go, e.program.arrow_comp ag bg,
        ← map_add, e.program.arrow_congr _ _ r, e.program.arrow_id]

theorem Burn.null {X : Board M D n} (h : Burn e X) (r : e.program.Runs X) :
    e.program.test.null (Cube.tot r.cube) := by
  induction h with
  | tile b => exact e.program.test.null_of_rel (b.rel r)
  | @via A B a _ f trim square ih =>
    let η : a.cube ⟶ r.cube := {
      app := fun s => e.program.arrow _ _ (f s)
      naturality := by
        intro s t le
        change e.program.arrow _ _ _ ≫ e.program.arrow _ _ _ =
          e.program.arrow _ _ _ ≫ e.program.arrow _ _ _
        rw [e.program.arrow_comp (a.go _) (trim t).go,
          e.program.arrow_comp (trim s).go (r.go _)]
        exact e.program.arrow_congr _ _ (square _)
    }
    exact (e.program.test.null_tot_iff η
      (fun s => trim_iso (a.cube.obj s) (r.cube.obj s) (trim s))).mp (ih a)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon
