module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.River.Snowpack
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Exhibit
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Piazza

/-!
Exhibit proof.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


section
variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [CycleAPI k] [GradeLaw (Space k)] [ChartDimAPI k]
variable {X Y T U : Space k} {f : Y ⟶ X} {v : U ⟶ Y} {p : U ⟶ T} {u : T ⟶ X}

lemma homotopy_dim {α : Op f} {d n m : ℤ} (h : α.Homotopy d)
    (s : IsPullback v p f u) [Good T] [Good U] (hu : Charted U)
    (hd : DimLE T n) (e : m = n-d) : DimLE U m := by
  rw [Course.dim_iff hu]
  intro t
  obtain ⟨b,hb⟩ := exists_dim_le_nat (CycleAPI.dim_finite U)
  obtain ⟨_, ⟨x,rfl⟩, top⟩ := Int.exists_greatest_of_bdd
    (P := fun i => i ∈ Set.range (@iDim _ _ U))
    (show ∃ b, _ from ⟨b,by
      rintro _ ⟨t,rfl⟩
      exact (dim_le_nat (CycleAPI.dim_finite U) b).mp hb (Set.mem_univ t)⟩) ⟨_, t, rfl⟩
  refine (top _ ⟨t,rfl⟩).trans ?_
  by_contra! high
  obtain ⟨z,r⟩ := (h.bijective s).2 (cl U x)
  have g : z ∈ grade T (iDim x + d) := h.reflect s (by rw [r, add_sub_cancel_right]; exact cl_grade x)
  rw [grade_eq_bot (fun y => ((hd.iDim_le y).trans_lt (by omega)).ne), Submodule.mem_bot] at g
  rw [g,map_zero] at r
  exact Cy.gen_ne_zero x (Cy.classMap_inj
    (fun y _ => top _ ⟨y,rfl⟩) (Cy.gen_mem_graded.mpr rfl) (Submodule.zero_mem _)
    (by rw [Cy.classMap_gen, map_zero, ← r]))

end

namespace Shape
variable {R : Roster} (S : Shape R)
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
variable [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
variable [CycleAPI R.k] [GradeLaw (Space R.k)] [ChartDimAPI R.k] [ChartChow R.k]
  [ChartChowAPI R.k] [ChowModelAPI R.k]
variable [S.Tidy] [ArenaLaws R] [TrimOrientLaws R] [S.River]

lemma displayed : S.ExhibitLaw where
  arena := S.perfectQP_arena
  trim := S.perfectQP_trim
  bridge {l} _ h := by
    have : NeZero l := ⟨by exact_mod_cast (h.pos.trans_le h.le).ne'⟩
    exact (River.bridge h).rep
  left sq cz _ hd := by
    have t := (S.perfectQP_trim _).pullback cz S.perfectQP_arena.charted sq
    have := cz.good
    have := t.good
    exact ⟨t, homotopy_dim (ArenaLaws.leave S _) sq t.charted hd (by omega)⟩
  right {l} _ h _ _ _ _ _ sq cx _ hd := by
    have : NeZero l := ⟨by exact_mod_cast (h.pos.trans_le h.le).ne'⟩
    have c := River.bridge h
    exact ⟨c.rep sq cx, ((c.base sq).dim cx.charted (by omega)).mpr hd⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
