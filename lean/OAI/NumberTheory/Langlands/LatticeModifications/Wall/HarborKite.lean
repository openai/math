module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fan.Glider
public import OAI.NumberTheory.Langlands.AG.Equiv

/-!
# For using slope estimates on the peak action
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall


open AG Space GD _root_.CategoryTheory

variable {R : Roster} {S : Shape R}

namespace Fan.Glider
variable {f : Fan S} (K : f.Glider)
  {X : Space R.k} {G : GD X} {u : X ⟶ S.atlas 1}
  (U : G.Map (S.gd 1) u)

abbrev stringUp : ELine (K.sky U).gd :=
  K.string.pull (K.rudder.equivariant_whisker U).map

lemma tip_eq : K.tip U = f.unitSlope • EPicR.cls (K.stringUp U) := by
  rw [tip, height, map_smul]
  exact congrArg _ (EPicR.pull_cls ..)

abbrev one := (K.sky U).map.trans U

abbrev wing (i : S.Panel) := (EQC.pull (K.one U)).obj (S.windrose i)

/-- Coordinate sections for the line. -/
def Coordinates : Prop :=
  ∃ (v : EQC.unit _ ⟶ (K.stringUp U).sheaf)
    (c : ∀ i : S.Panel,
      EQC.word (K.wing U) (List.replicate (f.w.D / f.w.b i) i) ⟶ (K.stringUp U).sheaf),
    (∀ i, Tangent.FiberPure (c i)) ∧
      ∀ x, x ∈ QC.surjLocus v.hom ∨ ∃ i, x ∈ QC.surjLocus (c i).hom

structure Kite : Prop where
  coords {X : Space R.k} {G : GD X} {u} (U : G.Map (S.gd 1) u) :
    K.Coordinates U
  perfect (l : ℕ∞) (h : 1 ≤ l) :
    PerfectLocal R.p (S.atlas l ×ₛ f.land) ∧
    PerfectLocal R.p (K.sky (S.forgetMap h)).gd.arr

end Fan.Glider

class Shape.KiteAPI (S : Shape R) : Prop where
  kite (f : Fan S) : ∃ K : f.Glider, K.Valid ∧ K.Kite

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
