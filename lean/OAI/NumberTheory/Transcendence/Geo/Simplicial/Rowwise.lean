module

public import OAI.NumberTheory.Transcendence.Geo.Cx.BackTowerExact
public import OAI.NumberTheory.Transcendence.Geo.Simplicial.Components
public import OAI.NumberTheory.Transcendence.Geo.Simplicial.EZ

/-!
# Rowwise homology equivalences

A map of bisimplicial objects which is a quasi-isomorphism in each row
induces a quasi-isomorphism on diagonals. Also the criterion for
projection to a simplicial set when the rows over simplices are acyclic.
-/

public section
noncomputable section
open CategoryTheory Simplicial Opposite

universe u

namespace OAI.NumberTheory.Transcendence.SC
open Cx

variable (A : Type*) [AddCommGroup A]

lemma qiso_of_partition {I : Type*} {X Y : I → SSet.{u}} {S T : SSet.{u}}
    {i : ∀ a, X a ⟶ S} {j : ∀ a, Y a ⟶ T}
    (f : S ⟶ T) (g : ∀ a, X a ⟶ Y a)
    (hi : IsPartition i) (hj : IsPartition j)
    (he : ∀ a, i a ≫ f = g a ≫ j a)
    (hq : ∀ a, (chainMap A (g a)).Qiso) : (chainMap A f).Qiso := by
  apply (qiso_chain_sum A i hi).cancel_right
  have e : (chainMap A f).comp (sum.desc fun a => chainMap A (i a)) =
      (sum.desc fun a => chainMap A (j a)).comp (sum.map fun a => chainMap A (g a)) :=
    sum.hom_ext fun a => by
      rw [Hom.comp_assoc, sum.desc_ι, Hom.comp_assoc, sum.map_ι, ← Hom.comp_assoc,
        sum.desc_ι, ← chainMap_comp, ← chainMap_comp, he]
  rw [e]
  exact (qiso_chain_sum A j hj).comp (sum.qiso_map _ hq)

namespace Bi

theorem diag_qiso {X Y : Bi AddCommGrpCat.{u}} (f : X ⟶ Y)
    (h : ∀ a, (simpMap (rowMap f a)).Qiso) : (dmap f).Qiso :=
  (ez_qiso_iff f).mpr ((towerMap f).qiso_tot h)

-- Avoid dot ambiguity with SC.free
@[expose, implicit_reducible] def linearize (X : Bi (Type u)) : Bi AddCommGrpCat :=
  X ⋙ copower A

variable {X Y : Bi (Type u)}

@[expose] def linearizeMap (f : X ⟶ Y) : X.linearize A ⟶ Y.linearize A :=
  Functor.whiskerRight f _

theorem diag_chain_qiso (f : X ⟶ Y)
    (h : ∀ a, (chainMap A (rowMap f a)).Qiso) :
    (chainMap A (diagMap f)).Qiso :=
  diag_qiso (linearizeMap A f) h

variable {C : Type*} [Category* C]

/-- Bisimplicial object constant in second direction. -/
@[expose, implicit_reducible]
def left (S : SimplicialObject C) : Bi C := CategoryTheory.Prod.fst _ _ ⋙ S

lemma diag_left (S : SimplicialObject C) : (left S).diag = S := rfl

@[expose] def diagTo {Z : Bi C} {S : SimplicialObject C} (f : Z ⟶ left S) :
    Z.diag ⟶ S := diagMap f

variable {S : SSet.{u}}

private abbrev one : SSet.{u} := (Functor.const _).obj PUnit

private lemma one_qiso : (aug A one).Qiso :=
  aug_qiso A PUnit.unit (fun _ => by
    change (chainMap A (𝟙 one)).H _ = _
    rw [chainMap_id, Hom.id_H])

private def pt {a} (x : S _⦋a⦌) : one ⟶ (left S).row a where
  app _ := ↾fun _ => x
  naturality _ _ _ := by
    ext
    exact (ConcreteCategory.congr_hom (S.map_id _) x).symm

private lemma pt_partition (a : ℕ) : IsPartition (pt (S := S) (a := a)) := by
  intro n
  exact Function.bijective_iff_has_inverse.mpr
    ⟨fun x => ⟨x,PUnit.unit⟩, fun _ => rfl, fun _ => rfl⟩

lemma rowTo_qiso (f : X ⟶ left S) (a : ℕ)
    {K : S _⦋a⦌ → SSet.{u}} (i : ∀ x, K x ⟶ X.row a)
    (hi : IsPartition i)
    (he : ∀ x n (z : K x _⦋n⦌), f.app (ij a n) ((i x).app _ z) = x)
    (hq : ∀ x, (aug A (K x)).Qiso) :
    (chainMap A (rowMap f a)).Qiso := by
  refine qiso_of_partition A _ (fun _ => SSet.const (Y := one) PUnit.unit)
    hi (pt_partition a) ?_ ?_
  · intro x
    ext n z
    exact he x _ z
  · intro x
    exact (one_qiso A).cancel_left (by rw [aug_map]; exact hq x)

end Bi
end OAI.NumberTheory.Transcendence.SC
