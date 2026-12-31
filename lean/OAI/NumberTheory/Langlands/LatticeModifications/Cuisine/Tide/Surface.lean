module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Coast
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Solver
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Heat
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.BridgeCases
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Primed.Reserve

/-!
# High crossing, high acquisition, and fee ratio, on any chambers.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Emission Filter
open scoped Ac

section

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type} {x : Lot K I} {y : Lot K J}

private theorem surface {B : Bight x y} (G : Bridge B)
    (X : Geo x) (Y : Geo y) (m : Moored x)
    [GeneralizedBooleanAlgebra Z] (f : Feed x y Z)
    (cross : ∀ W r r', B.Pass W r r' ↔ f.cross W r r')
    (seeds : ∀ {W i j r'}, f.sail W i j → Backs W j r' → G.Seeds W i r') :
    Surface f where
  floats := ⟨fun _ => X.float,fun _ => Y.float⟩
  ratio c l r u v _ := G.ratio X Y ((cross ..).mpr c) l r u v
  high l r a b s :=
    (cross ..).mp (Bridge.Board.pass X (G.board_of_backs X Y m l r a (seeds s b)))
  pull r b s w := by
    obtain ⟨t,p,a⟩ := G.exists_board X Y m r (seeds s b)
    exact ⟨t,p.live X Y w r,a,(cross ..).mp (p.pass X),fun _ => p.heat X Y,p.uheat X Y⟩

end

variable [Serre.Available.{0}] [Coast]
variable {K : Ac.{0}} [Tensor K]
variable {I : Type} {S : Theme I} {x : Years K S}
variable {U : UFrame I} {p : x.Buttons} {s : ℕ → ℕ} {F : Face} {m : S.Records}


theorem surface_lens
    {J : Type} {T : Theme J} {y : Years K T} {V : UFrame J}
    {q : y.Buttons} {n : T.Records} {b : U.Branch V} {k : Calendar x b y}
    (a : Primed U p s F m) (d : Primed V q s F n)
    (e : k.Match m n) (h : (k.harbor F m n).Plugged)
    (Z : Type) [GeneralizedBooleanAlgebra Z] :
    Surface (Feed.lens h Z) := by
  obtain ⟨G⟩ := bridge_lens a d e h
  exact surface G a.geo d.geo a.moored _ (Bight.lens_pass h)
    (Sails.seeds a.geo d.geo G)

theorem surface_rise {G : Face} {n : S.Records}
    (a : Primed U p s F m) (d : Primed U p s G n)
    (e : Rise U F m G n) (Z : Type) [GeneralizedBooleanAlgebra Z] :
    Surface (Feed.rise x U F m G n Z) := by
  obtain ⟨g⟩ := bridge_rise a d e
  exact surface g a.geo d.geo a.moored _ (Bight.rise_pass x U F m G n)
    (RiseSails.seeds a.geo d.geo g)

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
