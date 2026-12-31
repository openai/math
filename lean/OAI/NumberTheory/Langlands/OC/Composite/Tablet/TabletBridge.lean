module

public import OAI.NumberTheory.Langlands.OC.Composite.CompositeData
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.OC.BudgetBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
import OAI.NumberTheory.Langlands.OC.MatBasic
import OAI.NumberTheory.Langlands.OC.RealizationBasic

/-!
# Changing the bridge of a tablet

On any space one can keep specified slice presentations, rather than the
Hilbert-choice slices used in `Composite.tablet`. To see this we compare
arbitrary tablets with the same space. The limit of the sliced identity
matrix gives an integral isomorphism. Thus either tablet can have its
bridge rebased into the bundle of the other, with the same limit law on
generic arrows.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.OC.Composite

open scoped Ac
open ArithmeticIntersections

variable {I : Type} {U : UFrame I} {s : I → Scale}
variable {R : I → Arith} {S : Arith} {p : Arith.Passage U R S}
variable {d : ∀ i, Data (s i) (R i)}
variable [Arith.PairTwistAPI]

namespace Tablet

variable {X Y : Space (Scale.sigma U s)} {F : LField}
  {A B A' B' : S.Bundle}
  (x : Tablet p d X A) (x' : Tablet p d X A')
  (y : Tablet p d Y B) (y' : Tablet p d Y B')
  (e : Exhausts U d)

include e in
lemma integral_id :
    A.Integral A' (x.limit (F := F) x' (.id _)) := by
  have := x.limit_budget x' e (Mat.budget_id (F := F) _)
  rw [(twistLaw p e F).zero] at this
  exact Arith.Bundle.budget_zero.mp this

include e in
lemma limit_id_pair :
    x.limit (F := F) x' (.id _) ≫ₐ x'.limit (F := F) x (.id _) = aid _ := by
  rw [← x.limit_seq x' x e (Mat.budget_id ..).admissible (Mat.budget_id ..).admissible,
      Mat.id_seq]
  exact x.limit_id e

include e in
lemma limit_id_eq :
    x.limit (F := ⊥) x' (.id _) = x.limit (F := F) x' (.id _) := by
  rw [← x.limit_incl x' e (bot_le (a := F)) (Mat.budget_id ..).admissible, Mat.map_id]

include e in
private theorem exists_target :
    ∃ b : Arith.Bridge p x.source A', ∀ F,
      x.bridge.GenMor b (fun _ => aid _) (x.limit (F := F) x' (.id _)) ∧
      b.GenMor x.bridge (fun _ => aid _) (x'.limit (F := F) x (.id _)) := by
  let i : IsoA A.gen A'.gen :=
    ⟨x.limit (F := ⊥) x' (.id _), x'.limit (F := ⊥) x (.id _),
      x.limit_id_pair x' e, x'.limit_id_pair x e⟩
  have hh : A.Integral A' i.hom := x.integral_id x' e
  have hi : A'.Integral A i.inv := x'.integral_id x e
  have k := x.bridge.GenMor_via (hh.liftIso hi)
  rw [hh.map_liftIso_hom] at k
  refine ⟨x.bridge.via (hh.liftIso hi), fun F => ?_⟩
  rw [← x.limit_id_eq x' e, ← x'.limit_id_eq x e]
  exact ⟨k, Arith.Bridge.GenMor.iso_inv (e := fun _ => .refl _) (e' := i) k⟩

def target : Arith.Bridge p x.source A' := (exists_target x x' e).choose

theorem target_genMor {M : Mat X Y F} (hm : M.Admissible) :
    (x.target x' e).GenMor (y.target y' e) (x.arrow y M) (x'.limit y' M) := by
  have hx := ((exists_target x x' e).choose_spec F).2
  have hy := ((exists_target y y' e).choose_spec F).1
  have h := hx.seq ((x.genMor y e hm).seq hy)
  rw [← x.limit_seq y y' e hm (Mat.budget_id ..).admissible, Mat.seq_id,
      ← x'.limit_seq x y' e (Mat.budget_id ..).admissible hm, Mat.id_seq] at h
  simpa [target] using h

theorem target_id :
    x.bridge.GenMor (x.target x' e) (fun _ => aid _) (x.limit (F := F) x' (.id _)) :=
  ((exists_target x x' e).choose_spec F).1

theorem target_unique {b : Arith.Bridge p x.source A'}
    (hb : x.bridge.GenMor b (fun _ => aid _) (x.limit (F := F) x' (.id _))) :
    x.target x' e = b := by
  have eq : x.bridge.comp (x.target x' e) = x.bridge.comp b :=
    IsoA.ext (A.map_injective A' <|
      ((x.bridge.GenMor_comp _).unique (x.target_id (F := F) x' e)).trans
        (hb.unique (x.bridge.GenMor_comp _)))
  simpa only [Arith.Bridge.via_comp] using congrArg (x.bridge.via (B' := A')) eq

theorem target_self : x.target x e = x.bridge := by
  apply x.target_unique (F := ⊥)
  rw [x.limit_id e]
  exact x.bridge.GenMor_aid

theorem target_pair :
    (x.pair y).target (x'.pair y') e = (x.target x' e).tensor (y.target y' e) := by
  apply target_unique (F := ⊥)
  rw [← Mat.id_tensor, x.limit_tensor x' y y' e (Mat.budget_id ..).admissible
    (Mat.budget_id ..).admissible]
  simpa only [pair,tMap_aid] using! (x.target_id (F := ⊥) x' e).tMap (y.target_id (F := ⊥) y' e)

end Tablet
end OAI.NumberTheory.Langlands.OC.Composite
