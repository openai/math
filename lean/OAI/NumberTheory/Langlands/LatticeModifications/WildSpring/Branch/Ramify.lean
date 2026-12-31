module

public import OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Branch.Pour

/-!
# Ramifying before retagging
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Branch

open _root_.CategoryTheory AG Space Wall

variable {R : Roster} {S : Shape R} {A B : R.Alg} {O : Layer S} {b : Branch R.toGround}

open Crewed

def Lands (S : Shape R) : Prop :=
  ∀ {O : Layer S}, O.Valid → ∀ {T N m} {h : VHeight (O.param T)},
    h.Verdant → Layer.Keeps N m h →
    ∃ Y : Model O T, Y.Nice ∧ Y.Loose N ∧ (h.over Y.map).Represented

/-- The ramification stage. No retagging here. -/
theorem ramify [HeightModelAPI R.k] [ChartedAPI R.k] [CutNormal R.k]
    [LiningAPI R] [Crewed.AirAPI S] [Crewed.ClimateAPI S]
    [SwayAPI S] [VNearAPI R.k] (land : Lands S)
    {T : Trait S} {X : Model O T} {N : Precision S}
    (green : ∀ (d : Trickle b O) (h : VHeight (O.param T)),
      h.Verdant → (d.steam h).Verdant)
    (x : X.Nice) (xl : X.Loose N) (D : VDivR X.param) :
    ∃ (Y : Model O (b.trait T)) (E : VDivR Y.param) (d : Trickle b O),
      Y.Nice ∧ Y.Loose (b.prec N) ∧ Flows d D E := by
  obtain ⟨d⟩ := b.trickles x.layer
  obtain ⟨m,⟨s⟩⟩ := xl
  obtain ⟨L,hL⟩ := x.noble.ample
  obtain ⟨h,hk,-,hv,hm⟩ := x.drops_model s L hL
  obtain ⟨Y,y,yl,hr⟩ := land x.layer (green d h hv) (d.steam_keeps h x.layer hk)
  have p : Pairing d h X Y := ⟨x.layer,hm,hr⟩
  obtain ⟨P,a⟩ := p.exists_pipe y
  obtain ⟨E,f⟩ := a.flows D
  exact ⟨_,_,_,y,yl,f⟩

end OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Branch
