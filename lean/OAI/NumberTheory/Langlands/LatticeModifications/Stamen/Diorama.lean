module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Calibrate
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Pin
public import OAI.NumberTheory.Langlands.LatticeModifications.Mullion
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Revel

/-!
# A gauge with actors and a gate-test criterion
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen
open Sweep DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane Probe
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {ι : Type} {U : Studio ι} {L : Lab ι} {m : Seal.Mode} {K : Heart} {d : ℕ}
    {σ : Lab.Stencil Unit ι}

abbrev Clear (g : U.Gauge L m K) (v : (hall U L m).C.Obj) (p : U.test.Packet) :=
  g.Y.metal.price.Icc 0 0 ((g.atEye p).obj v)

abbrev gen (U : Studio ι) (L m) (w : U.seed.Obj) :=
  (hall U L m).C.triCat.pack (((U.stage L).gen m).obj w)

variable {A : Ac.{0}} [Tensor A]
    {g : U.Gauge L m K} {e : Performance (hall U L m).C A} {T : ActionA K.C A}

abbrev cues (g : U.Gauge L m K) (e : Performance (hall U L m).C A) (T : ActionA K.C A) :=
  ∀ p, e.action.ModData T (g.Γ p)

structure Diorama (g : U.Gauge L m K) (e : Performance (hall U L m).C A)
    (T : ActionA K.C A) (n : A → ℝ) : Prop where
  good : g.Good
  revel : (hall U L m).Revel n e
  exact (a) : (T.right a).Exact
  clear (a v p) : Clear g v p → Clear g ((e.actor a).ob v) p

variable {F G : Enh (hall U L m).C (hall U L m).C}

abbrev hook {y : A} (i : e.actor y ≅ F) (β : F ⟶ G) (v : (hall U L m).C.triCat.ac) :=
  (hall U L m).C.triCat.packMor (atV (i.hom ≫ β) v)

/-- A paying gate tester through a pencil of heights,
uniform over the chosen picker and slate of slits. -/
def Glowing (c : cues g e T) (n : A → ℝ)
    (slits : Set (PIT.Scalar K.C)) (P : U.test.Pencil (one d) σ)
    (height : ℚ → ℝ) (picker : ℚ → U.seed.Obj → Prop) (β : F ⟶ G) (r ξ : ℝ) : Prop :=
  ∃ (y : A) (i : e.actor y ≅ F) (p : Bulb y), n p.lamp = 1 ∧ n p.dress = r ∧
    ∀ s w, picker s w → ∀ x : ℚ, height s ≤ x →
      let b := rayPacket P x
      let v := gen U L m w
      U.roll.live w b ∧ Clear g (G.ob v) b ∧
        ∀ t ∈ slits, Pierces (c b) p (hook i β v) ξ (t.app _).range

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
