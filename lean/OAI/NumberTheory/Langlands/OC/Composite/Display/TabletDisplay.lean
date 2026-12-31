module

public import OAI.NumberTheory.Langlands.OC.Composite.Tablet.TabletBridge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimNeutral
import OAI.NumberTheory.Langlands.OC.RealizationRank

/-!
# Variable-slice presentation of composite wire interpretations

We can choose the slice presentations at the leaves of the wires. The
limit tablets still target the fixed `Composite.data`. The choice of
presentation is per use; in particular, this lets us interleave default
and preferred choices on the same diagram.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.OC.Composite

open scoped Ac
open ArithmeticIntersections

variable {I : Type} {U : UFrame I} {s : I → Scale}
variable {R : I → Arith} {S : Arith} (p : Arith.Passage U R S)
variable (d : ∀ i, Data (s i) (R i))

structure Display (X : Wire (Scale.sigma U s)) where
  interim : S.Bundle
  raw : Tablet p d X.space interim

namespace Display

variable {X Y : Wire (Scale.sigma U s)}

abbrev one : Display p d .one := ⟨_, .one p d⟩

variable {d}

lemma ui_leaf (e : Exhausts U d) {Z : Space (Scale.sigma U s)} (z : Z.Slice) :
    Arith.UI U (fun i => (d i).atom (z.space i)) := by
  refine Arith.UI.of_neutral ⟨Z.rank+1, ?_⟩ ((e.good ⊥).mono fun _ hi => hi.neutral _)
  filter_upwards [e.good ⊥, z.rank.eventually_le_const (lt_add_one _)] with i h k
  exact (h.atom_rank _).trans_le k

abbrev leaf (e : Exhausts U d) {Z : Space (Scale.sigma U s)} (z : Z.Slice) :
    Display p d (.leaf Z) :=
  ⟨_,⟨z,_,fun _ => .mk (.leaf _),p.bridge (ui_leaf e z)⟩⟩

abbrev canonical (e : Exhausts U d) (Z) : Display p d Z :=
  ⟨_, tablet p e Z⟩

variable {p}
variable (x : Display p d X) (y : Display p d Y)

abbrev pair : Display p d (X.pair Y) :=
  ⟨_, x.raw.pair y.raw⟩

variable [Arith.PairTwistAPI] (e : Exhausts U d)

def bridge : Arith.Bridge p x.raw.source ((data p e).obj X) :=
  x.raw.target (tablet p e X) e

theorem bridge_canonical (Z) :
    (canonical p e Z).bridge e = (tablet p e Z).bridge :=
  (tablet p e Z).target_self e

theorem bridge_one : (one p d).bridge e = p.unit := bridge_canonical e .one

theorem bridge_pair :
    (x.pair y).bridge e = (x.bridge e).tensor (y.bridge e) :=
  x.raw.target_pair (tablet p e X) y.raw (tablet p e Y) e

theorem genMor {F : LField} {M : Mat X.space Y.space F} (h : M.Admissible) :
    (x.bridge e).GenMor (y.bridge e) (x.raw.arrow y.raw M) ((data p e).map X Y M) :=
  x.raw.target_genMor (tablet p e X) y.raw (tablet p e Y) e h

end Display
end OAI.NumberTheory.Langlands.OC.Composite
