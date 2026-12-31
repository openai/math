module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Action
public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
public import OAI.NumberTheory.Langlands.AG.Equiv

/-! # Hasse graph space -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Action
open AG Space CategoryTheory

variable {p : ℕ} [Fact p.Prime] {n b D : ℕ}
    {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
    {X : Space k} {G : GD X} {s : GhostSystem p G n}
    {F : Action s D} {L : s.Lat} {σ : Sig b n}
    {A B : CommAlgCat.{0} k}

/-- The family of all graphs. -/
structure Model (F : Action s D) (L : s.Lat) (σ : Sig b n) where
  Y : Space k
  f : Y ⟶ X
  rep : Representable f
  uc : UniversallyClosed f
  per : PerfectLocal p Y
  graph {A : CommAlgCat.{0} k} [PerfectRing A p] (y : Y A) : (F.pair L (f.app y)).Graph σ
  map {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
    (φ : A ⟶ B) (y : Y A) (i j) :
    ((graph y).C i j).map φ.hom.toRingHom = (graph (Y.map φ y)).C i j
  uniq {A : CommAlgCat.{0} k} [PerfectRing A p] {y z : Y A}
    (e : f.app y = f.app z) (h : ∀ i j, (graph y).C i j = (graph z).C i j) :
    y = z

  lift {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) (z : (F.pair L x).Graph σ) :
    ∃ y : Y A, f.app y = x ∧ ∀ i j, (graph y).C i j = z.C i j

/-- Graph model exists under margin over perfect-local bases. -/
def ModelAPI (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p]
    [PerfectRing k p] : Prop :=
  ∀ {n b D} {X : Space k} {G : GD X} [PerfectLocal p X] {s : GhostSystem p G n}
    {F : Action s D} {L : s.Lat}, F.Margin L b → ∀ σ : Sig b n, Nonempty (F.Model L σ)

end OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Action
