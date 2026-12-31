module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot.SendOff

/-!
# Direct arrows to length

Fixed-width endpoint: after specialization across a branch, complete
the measurement using a campaign of width-specific Actual readings.
Width and terrain fixed at each reading (but allowed to differ between
readings). This construction targets an ultraproduct of **bare**
endpoints: each bare endpoint can subsequently be sampled by whatever
paid reading we want.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film

open Supply Travel Emission _root_.CategoryTheory
open scoped Ac

variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {S : Script}

variable (q : Film l K S)

abbrev pad (F : Face) (t : Terrain l y) : (S.theme Index).Pad frame :=
  (q.canon F t).stop F

abbrev finalPad (V : UFrame J) (F : Face) (T : J → Terrain l y) :
    (S.theme (StageIdx J)).Pad (stage V) :=
  (q.finalPoint V F T).stop F

abbrev finalYears (W : J → ℝ) := q.years (W ∘ (Sigma.fst : StageIdx J → J))

abbrev finalPatch (T : J → Terrain l y) := q.patch (T ∘ (Sigma.fst : StageIdx J → J))

variable [Serre.Available.{0}] (D : Depot K)

/-- Terminal at palette F, measuring the part c. -/
abbrev terminal (c F : Face) (t : Terrain l y) (w : ℝ) : Lab.Venue (orth c) :=
  D.hub (q.years fun _ => w) c (q.pad F t)

/-- Catalog of terminals. -/
abbrev collection (V : UFrame J) (c F : Face) (T : J → Terrain l y) (W : J → ℝ) :
    Lab.Catalog V (orth c) :=
  Lab.Catalog.family V fun j => q.terminal D c F (T j) (W j)

variable {R : Theme I} {x : Years K R} {V : UFrame J} {b : U.Branch (stage V)}

/-- Direct measurement on the bare venues. -/
def direct (c F : Face) (T : J → Terrain l y) (W : J → ℝ)
    (k : Shift x b (q.finalYears W)) (i : R.Pad U) :
    (D.hub x c i).C ⟶ (q.collection D V c F T W).book.C :=
  D.sendOff k (q.finalPatch T)
    (W := V) (Z := fun _ => frame) (.id _) c F i (q.finalPad V F T)

end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
