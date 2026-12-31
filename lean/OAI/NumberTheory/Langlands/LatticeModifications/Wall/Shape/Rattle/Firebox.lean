module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fuel
public import OAI.NumberTheory.Langlands.AG.QIdeal.Ops

/-! # A common ideal for a whole fire fixture -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG

variable {R : Roster} {S : Shape R}

namespace Shape.Rattle

variable (r : S.Rattle)

def Hot.fire (u : R.I → ℕ) (z : r.Hot) :
    QIdeal (Layer.plain S 1).space where
  val x := z.burr zero_lt_one ((core.proj R.p _).hom ((@id (R.Coord _) x.1) ^ u z.i))
    ((S.page 1).app x.2)
  naturality φ x := by
    erw [Hot.burr_map, ← (S.page 1).naturality]
    congr 1
    change (core.proj R.p _).hom (((core.map R.p φ).hom x.1) ^ _) = _
    erw [← map_pow]
    exact congrArg (fun g => g.hom ((@id (R.Coord _) x.1) ^ u z.i)) (core.map_proj R.p φ)

/-- Product center, blowing up yields the incidence-resolution base. -/
def firebox (u : R.I → ℕ) : QIdeal (Layer.plain S 1).space :=
  ∏ z, Hot.fire r u z

variable {r} {A : Ordnance S}

lemma Spark.firebox_eq (o : r.Spark A) : r.firebox o.order = ∏ z : r.Hot, z.hub o :=
  rfl

lemma Spark.good_firebox (o : r.Spark A) :
    (Layer.plain S 1).generic ⊆ (r.firebox o.order).good := by
  rw [o.firebox_eq]
  generalize (Finset.univ : Finset r.Hot) = s
  classical
  induction s using Finset.induction with
  | empty => simp [QIdeal.one_eq_top]
  | insert z s hz ih =>
    rw [Finset.prod_insert hz,QIdeal.good_mul]
    refine Set.subset_inter ?_ ih
    intro p h
    apply z.hub_good o (𝟙 _)
    simpa

end Shape.Rattle
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
