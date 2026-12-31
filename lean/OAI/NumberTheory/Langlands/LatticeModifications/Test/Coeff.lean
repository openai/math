module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Tariff
public import OAI.NumberTheory.Langlands.LatticeModifications.Metal
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Leg
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Crew
public import OAI.NumberTheory.Langlands.BUP.Map

/-!
# Tester coefficient compatibility
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test
open _root_.CategoryTheory DG Lab


variable {ι I : Type} (S : Test ι) {U : UFrame I}
  (M : I → Metal) (K : BUP U (fun i => (M i).C))
  (h : K.MatchesNow (fun i => (M i).price))
  (f : ∀ i, S.Feasible (M i).C) (g : S.Feasible K.cat)

/-- Existence of a gathering map, comparing mix of venues with
venue of mixed coefficients. -/
def Mixes : Prop :=
  let V := fun i => S.venue (M i).price (f i)
  let W := S.venue (K.nowPrice (fun i => (M i).price) h.priced) g
  let V' := Venue.mix U V
  let L := (Catalog.family U V).bup
  ∃ F : V'.C ⟶ W.C,
    V'.Leg W S.cone (.id ι) (.id ι) F 1 ∧
    L.ViaD K S.T.bar id (fun _ => 𝟙 _) F ∧
    ∀ X : (S.Rep K.pre).Obj, ∃ x : L.pre.Obj,
      (∀ i, Nonempty (x.1 i ≅ (K.eval i).enh.comp X)) ∧
      Nonempty (F.obj (L.ob x) ≅ K.q.comp X)

class CoeffLaw : Prop where
  showLeg {ι : Type} {S : Test ι} {d} (r : S.Rich d) (M N : Metal) (F : M.C ⟶ N.C)
    {c : ℝ} (f g) : M.price.Complete → N.price.Complete →
      F.Shows M.price N.price c →
      (S.venue M.price f).Leg (S.venue N.price g) S.cone (.id ι) (.id ι) (F.diag S.T.bar) c
  mixes {ι I : Type} {S : Test ι} {d} (r : S.Rich d) {U : UFrame I} [U.CI] (M : I → Metal) :
    (∀ i, (M i).price.Complete) → ∀ (K : BUP U _) h f g, S.Mixes M K h f g

end OAI.NumberTheory.Langlands.LatticeModifications.Test
