module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.DeformationAPI.DeformAPI
public import OAI.NumberTheory.Langlands.LawEnvelope
public import OAI.NumberTheory.Langlands.Law.Port
public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.PureAPI.Pure
import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Rank
import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Deform.Frame
import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Relation
import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Deform.StrictPort
import OAI.NumberTheory.Langlands.Law.Split
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Proof of the deformation lemma

Strategy:

* By port criterion we work locally on a finite tuple; the proposed
  rank respects split enlargements (`Rank`).
* The differential yields a Kronecker frame (`Frame`).
* Build a relation chart (`Relation`). Its projection p is pure:
  first cut down to a jointly spanning representation.
* Strictify using rotation (`Wk/Rotate`), then section p after
  enlargement by a corollary of joining (`Purify`, `StrictPort`).
* Read the section on a free wire (`Split`): this chooses the
  lower-left entries of a triangular representation, proving
  admissibility (`SplitPort`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac

open ActionA Law

section

open Deform Wk Kronecker

variable {A H C : Ac.{0}} [Tensor A] [Abel H] [Measured H]
variable {S : ActionA C A} {T : ActionA H A}

/-- The action by a tuple. -/
private def portArrow (S : ActionA C A) {X : C} (f : Mor X X) :
    Mor (orbit S X) (orbit S X) :=
  Wk.mk (fun a => S.map f (aid a))
    (fun g => by
      change S.map (aid _) g ≫ₐ _ = _ ≫ₐ S.map (aid _) g
      rw [← S.map_seq, ← S.map_seq]; simp)
    (fun a b => by
      have h := S.assoc_nat f (aid a) (aid b)
      rw [tMap_aid] at h
      exact h)

variable [Abel A] [Measured A] [TensorMeasured A]
variable [PortCriterion] [PureAPI] [EnvelopeAPI]

private theorem deformed (join : JoinPrinciple A) (real : T.IsRealizable)
    (r : Input S T) : Compatible S (internal S r.d.rank) := by
  have b : Flat T := real.measured.right_exact
  apply PortCriterion.of_endo _ _ r.d.split
  intro X n f
  let a (i) := portArrow S (f i)
  let c := r.frame b a
  have hp : c.Admitted :=
    (c.chart b).admitted join real b
      (c.pure b (exact_strict real.measured.left_exact _)
        (exact_strict real.measured.left_exact _))
  have m : c.mass = r.d.rank (aid X) := by
    rw [Differential.rank_aid]
    exact congrArg₂ _ ((len H).iso ((af r.V).iso (S.unit X)))
      ((len H).iso ((af r.W).iso (S.unit X)))
  have k : c.rk = fun D => r.d.rank (Fmt.pair S (⟨X, X, f⟩ : Fmt C _) D) := by
    funext D
    unfold c
    rw [Input.rk_frame, app_pencil]
    refine congrArg _ (Finset.sum_congr rfl ?_)
    intro i _
    change S.map (f i) (aid (src D)) ≫ₐ S.map (aid X) (edge D i) = _
    rw [← S.map_seq, Mor.seq_aid, Mor.aid_seq]
    rfl
  rw [Frame.Admitted, m, k] at hp
  exact hp

end

theorem proveDeformation [PortCriterion] [PureAPI] [EnvelopeAPI] :
    DeformationAPI where
  deform := by
    intro _ _ _ _ _ _ _ join _ _ _ _ real F G m n d h
    exact ⟨_, deformed join real ⟨⟨F, m.app, m.natural⟩, ⟨G, n.app, n.natural⟩, d, h⟩,
      d.split.rk_internal _⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
