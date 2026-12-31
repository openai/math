module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Layout

/-!
# Layout’s chamber cone and dimension alignment
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign
open Filter Set Sampling Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {B : Type} [Fintype B] [DecidableEq B]
  {I : Type*} {U : UFrame I} {v : I → Venue l y}
  {Q : Shape (l.roster B)} {C : Scene Q l.field}


lemma Layout.goodCone {Z} (M : Layout l y Z) : Crystal.GoodCone M.cone :=
  let v : Empty → Venue l y := Empty.elim
  let s : Stand v Z := ⟨fun k => ⟨M.reading k,M.base k,⊥,fun _ => none⟩⟩
  s.goodCone

lemma dim_shape (p : Viewlet l y B) :
    p.shape.dim = Fintype.card B * S.clock.totalDim := by
  have e (i : B) : (p.shape.profile i).totalDim = S.clock.totalDim :=
    ((y (p.slot i)).arr (p.side i)).totalDim_eq
  show ∑ i : B, (p.shape.profile i).totalDim = _
  simp [e]

lemma card_pegboard {Z} {p : Viewlet l y B}
    (hv : p.Views Z) {v} (hc : p.Sees v C) :
    Fintype.card (S.Pegboard Z) = Q.dim := by
  rw [hc.shape,dim_shape,Fintype.card_congr hv.index]
  rw [Fintype.card_prod,ClockData.card_osc]

end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
