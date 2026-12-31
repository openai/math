module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Twinkle

/-!
# Matching columns for horizontal blends

For Blend comparison we cover the second cut. We require more than
`Row`: a matching column from an auxiliary source, covering both cuts
in the lamps. At arithmetic activations the column can take source
on ambient currency.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply PIT Emission Filter

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I J : Type} {U : UFrame I} {V : UFrame J}
  {S : Script} {T : Theme J}

namespace PIT
variable {B : Bench} {p : Lamp B} {B' : J → Bench} {q : ∀ j, Lamp (B' j)}
  {L : Lens p.eye V (fun j => (q j).eye)} {Y : B.N} {Y' : ∀ j, (B' j).N}

def ColumnMatch (p : Lamp B) (V : UFrame J) (q : ∀ j, Lamp (B' j))
    (L : Lens p.eye V (fun j => (q j).eye))
    (y : L.Cross Y Y') (P : p.Cut Y) (Q : ∀ j, (q j).Cut (Y' j)) :=
  ∃ X X', ∃ x : L.Cross X X', ∃ f g, L.Rel x y f g ∧ P = (p.eye.map f).range ∧
    ∀ᶠ j in V.f, Q j = ((q j).eye.map (g j)).range

theorem RangePair.columnMatch {y : L.Cross Y Y'} {P Q}
    (h : RangePair p V q L y P Q) : ColumnMatch p V q L y P Q := ⟨_,_,y,h⟩

end PIT

namespace XP

section
variable {x : Year K S} {y : Years K T} {m : S.Record} {n : T.Records}

/-- Coupon comparison by matched columns. -/
def Plash (f : Foot (x.rod m) V (y.rod n)) (F : Face)
    (t : Torch x x.lamp) (u : Narrow y) : Prop :=
  ∀ c k (A : Tokens), A ⊆ m.tray.kit.tokens → A.Fits F → A.Plain →
    ColumnMatch x.lamp V (fun j => (y j).lamp) f.lens (f.grade.v (deg A))
      (t.cut m c k A) (fun j => (u j).cut (n j) c k A)

end

variable {S₀ : Theme I} {x : Years K S₀} {y : Years K T} {b : U.Branch V}

/-- Over a branch. -/
def Plashes (h : Calendar x b y) (F : Face)
    (t : Narrow x) (u : Narrow y) (m : S₀.Records) (n : T.Records) :=
  ∀ᶠ i in U.f, ∀ ok, Plash ((h.day i).foot (m i) n ok) F (t i) u

end XP
end OAI.NumberTheory.Langlands.LatticeModifications
