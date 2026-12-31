module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.PoolMap
public import OAI.NumberTheory.Langlands.Simulcast
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay

/-!
# Recognize a sample through a display

Suppose we want to sample a family of representations in some venues.
We have maps to other venues displaying exactly the same prices.
Then to sample the representations it's enough to sample their images.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.PoolLeg

open _root_.CategoryTheory DG _root_.Filter
open Catalog (family)

variable {I ι : Type} {L : Lab ι} {U : UFrame I} {V W : I → Venue L}
    {g : ∀ i, (V i).C ⟶ (W i).C} (p : PoolLeg U V W (.id ι) g 1)
include p

private theorem reflect {x : ∀ i, (V i).C.Obj}
    (b : (family U W).bup.Bulk (fun i => (g i).obj (x i))) :
    (family U V).bup.Bulk x := by
  obtain ⟨⟨a,b,k⟩,m,t⟩ := b
  refine ⟨⟨a,b,?_⟩, m, ?_⟩
  · filter_upwards [k, p.eventually,p.source.staffed,p.target.staffed] with i h l v w
    have d := l.shows v w L.base_mem
    exact ⟨d.high_iff.mp h.1,d.low_iff.mp h.2⟩
  · filter_upwards [t,p.eventually] with i h l
    refine le_trans (le_of_eq ?_) h
    change ((1 : ℝ) • (V i).P.fare _ _).m = ((1 : ℝ) • (W i).P.fare _ _).m
    rw [one_smul,one_smul]
    exact ((l.base.mass (x i)).trans (one_mul _)).symm

variable [BookLaw] [Price.InitialAPI]

/-- Lift a representation in the bounded ultraproduct.
It's sufficient to lift the rows representing it. -/
theorem lift_issues {G : Graph} {x : ∀ i, G.Rep (V i).C.Obj}
    {y : G.Rep (mix U W).C.Obj}
    (s : (family U W).bup.Issues (fun i => (x i).post (g i).h) y) :
    ∃ t, (family U V).bup.Issues x t ∧ Nonempty (y ≅ t.post (mixMap U V W g).h) := by
  have l := Catalog.lenient p.target.stock.inPrint.valid
  have b : (family U V).bup.RepBulk x := fun v => p.reflect (s.repBulk l v)
  exact ⟨_, b.issues, s.unique (p.via.issues b.issues) l⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.PoolLeg
