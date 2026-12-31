module

public import OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg.Rule

/-! Compatibility with reading classes as products in cohomology. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg
open AG Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]

section
variable {X Y Z U : Space k} {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X}

def multiply (α : Op f) (x : A Y) : Op f :=
  α.thenAs x (Category.id_comp _)

private lemma base {u : U ⟶ X} {v : Z ⟶ U} (s : IsPullback g v f u)
    (rf : BRep f) (α : Op f) (x : A Y) :
    (multiply α x).base s = multiply (α.base s) (A.pull g x) :=
  Op.thenAs_base _ _ rf (.id _) s (.id_vert _) (Category.id_comp _) s

private lemma through (rf : BRep f) (rg : BRep g) (e : g ≫ f = h)
    (α : Op f) (β : Op g) (x : A Y) :
    (multiply α x).thenAs β e = multiply (α.thenAs β e) (A.pull g x) := by
  have z := Op.interchange x β (.id _) rg (.id_vert _) (Category.comp_id _) (Category.id_comp _)
  rw [Op.base_id] at z
  rw [multiply, Op.assoc _ _ _ rf (.id _) rg _ _ (Category.comp_id _) e, ← z]
  exact (Op.assoc _ _ _ rf rg (.id _) e (Category.id_comp _) _ e).symm

private lemma both (rf : BRep f) (rg : BRep g) (e : g ≫ f = h)
    (α : Op f) (β : Op g) (x : A Y) (y : A Z) :
    (multiply α x).thenAs (multiply β y) e =
      multiply (α.thenAs β e) (A.pull g x * y) := by
  rw [through rf rg]
  unfold multiply
  rw [← Op.assoc _ _ _ rf rg (.id _) e (Category.id_comp _)]
  rw [Op.assoc _ _ _ (e ▸ rg.comp rf) (.id _) (.id _) _ _ (Category.id_comp _) (Category.id_comp _)]
  rfl
end

variable {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {w v : List (Step n E)} {Y Z : Space k}

theorem insert_multiply
    (α : Op (source p w Y)) (β : Op (source p v Z))
    (r : BRep (source p w Y)) (s : BRep (source p v Z))
    (x : A (chain p k w ×ₛ Y)) (y : A (chain p k v ×ₛ Z)) :
    insertSteps (multiply α x) (multiply β y) =
      multiply (insertSteps α β)
        (A.pull (prod.map (chain.left ..) prod.fst) x *
         A.pull (prod.map (chain.right ..) prod.snd) y) := by
  unfold insertSteps
  erw [base _ s, both r (s.base (double (chain.isPullback ..).flip Y Z))]

theorem carry_multiply [JetOrientation p k n E]
    (σ : Equiv.Perm E) (l : ℕ)
    (α : Op (source p w Y)) (x : A (chain p k w ×ₛ Y))
    (r : BRep (source p w Y))
    (d : BRep (returnLeg.drop w l (latSpace.F p k n 1 σ) (𝟙 _))) :
    carry σ l (multiply α x) =
      multiply (carry σ l α) (A.pull (prod.map (returnLeg.path ..) (𝟙 _)) x) := by
  have s := r.base (extra (pb.isPullback (chain.src ..) (latSpace.F p k n 1 σ)) Y)
  have t := d.base (prod.map_fst_pb _ Y)
  unfold carry
  erw [base _ r, through s t, ← A.pull_comp]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg
