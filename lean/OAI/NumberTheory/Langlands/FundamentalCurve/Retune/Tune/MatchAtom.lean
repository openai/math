module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Basic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Change
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Retag.Cost
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Budget

/-! Matching atoms by coordinates. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Retune
open CategoryTheory Sites Forms

variable {k l : Type} [Field k] [Field l]

namespace Tune
variable [Points k] [Points l] {e : Retag k l} {neg : Bool}
  (t : Tune e neg) {R S : CommAlgCat.{0} k}
open Budget
variable {n : ℕ}

def Matches (a : BillAtom k n) (b : BillAtom l n) : Prop :=
  ∀ {R S} (f : R ⟶ S) {x u}, a.Coord f x u ↔ b.Coord (e.via f) (t.pi R x) u

lemma match_theta : t.Matches (BillAtom.theta k) (BillAtom.theta l) :=
  @t.theta

variable {t} {a : BillAtom k n} {b : BillAtom l n} (h : t.Matches a b)

namespace Matches
include h

lemma mer (d : Deco (e.al S)) (p u) :
    a.Coord (e.deco d).mer p u ↔ b.Coord d.mer (t.pi S p) u := by
  refine (h _).trans ⟨?_,?_⟩
  · exact fun h => h.post (e.merIso d).hom
  · exact fun h => h.post (e.merIso d).inv

lemma unitCost (f : R ⟶ S) (c p r) :
    UnitCost c a f p r ↔ UnitCost (e.cost c) b (e.via f) (t.pi S p) r := by
  unfold UnitCost
  exact exists_congr fun _ => and_congr (h _) .rfl

omit h in
private lemma cc {f : R ⟶ S} {d : Deco S} {c p r} :
    CoordCost c a f d p r ↔
      (∃ u, ∃ g : a.Coord d.mer p u,
        c.Covers (f ≫ d.mer) (Trop.of_tuple k u g.spans) r) ∧
      (d.unitBills → UnitCost c a f p r) :=
  ⟨fun h => ⟨h.cov, h.unitCost⟩, fun h => ⟨h.1,h.2⟩⟩

lemma coordCost (f : R ⟶ S) (d : Deco (e.al S)) (c p r) :
    CoordCost c a f (e.deco d) p r ↔ CoordCost (e.cost c) b (e.via f) d (t.pi S p) r := by
  rw [cc,cc]
  refine and_congr (exists_congr fun u => ex_proof (h.mer d _ _) fun _ _ => ?_)
    (imp_congr .rfl (h.unitCost ..))
  refine (e.covers_mer ..).trans ?_
  rw [e.merTropic_of_tuple]

end Matches
end Tune

end OAI.NumberTheory.Langlands.FundamentalCurve.Retune
