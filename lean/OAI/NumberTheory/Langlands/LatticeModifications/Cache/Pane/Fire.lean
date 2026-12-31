module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Aura
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Face

/-! Safety-facing claims at station. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory Supply PIT Emission Cuisine DG Rees Stand

def Linkage {ι : Type} {L : Lab ι} (X : L.Venue) : Prop :=
  ∀ ⦃z⦄, z ∈ L.tube → ∀ ⦃z'⦄, z' ∈ L.tube → (X.P.price z).MapBounded (X.P.price z') (𝟭 _)

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
    [Serre.Available.{0}]
    {h : Perch x U F G m} {M : Type}
    (t : Trolley h M)

/-- Power for the pricing argument. No lease assumptions. -/
structure Burner : Prop where
  hearth {z} : z ∈ F.cone.tube → Hearth (h.vX.P.price z) h.j
  linkX : Linkage h.vX
  linkY : Linkage h.vY
  auraX (D : Gleaner x U m) : D.Good 1 → ∀ ⦃z⦄, z ∈ F.cone.tube →
    Aura (h.vX.P.price z) D.metal.price (h.glanceX D).rep (fun _ => True)
  auraY (D : Gleaner x U m) : D.Good 1 → ∀ ⦃w⦄, w ∈ G.cone.tube →
    Aura (h.vY.P.price w) D.metal.price (h.glanceY D).rep t.HotY

variable [GeneralizedBooleanAlgebra M]

def Spark : Prop :=
  ∀ ⦃z⦄, z ∈ F.cone.tube → ∀ q, t.HotY q →
    Pipe (h.vX.P.price z) h.j (h.vX.P.price z) (t.hull.T q).src

structure Fire : Prop extends Burner t where
  spark : Spark t
  pilot {z w} : z ∈ F.cone.tube → w ∈ G.cone.tube → ∀ i,
    Pipe (h.vX.P.price z) h.j (h.vY.P.price w) ((vert _ i).enh.comp t.hull.S.src)
  realizes : t.Safe → t.Realizes t.rack
  accord : t.Safe → ∀ D : Gleaner x U m, D.Good 1 →
    ∀ q, t.HotY q → t.rack.Sync (h.glanceX D) (h.glanceY D) q

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
