module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Facade
public import OAI.NumberTheory.Langlands.Price.InitialAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Facade.Both.FacadeBalance
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Facade.FacadeLane
import OAI.NumberTheory.Langlands.LatticeModifications.Register.Valid.ReadDegree

/-! Facade settlement via the deferred podium. -/


namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Facade
open DG Lab Supply PIT _root_.CategoryTheory _root_.Filter Topology

variable {r : Wall.Roster} {I : Type} {S : Wall.Shape r} {B : Machine I}
  {x y : Pod S B} {v : Arena S B} {o : v.Bids} {M : Metal}
  {W : Stall v o M} {K : Key} {sat : ℚ}

variable [ClimbLaw]

private lemma sharp_of_climb {ι : Type} [Finite ι] {L : Lab ι}
    {P : Chevron L} {D d C μ} {η}
    (right : P.Right η)
    (key : P.K = Climb.key D d C μ) (hm : 0 < μ)
    (cert : Climb.Cert P.path P.W d (2*C) (2*μ)) :
    ∃ A, P.podium.Sharp P.K A := by
  have ok := right.ok
  have bench := right.bench
  rw [key] at ok bench ⊢
  refine ⟨Climb.constant D d (2*C) (2*μ),⟨?_,rfl,rfl⟩⟩
  exact ClimbLaw.works D d (2*C) (2*μ) ok.d_pos ok.le ok.C_pos (by positivity)
    P.W bench P.path right.safe cert

namespace Both

variable {t : Duo x y v} {h : t.Links o}
    {q : Award x y} {D d : ℕ} {μ : ℝ} {budget : Budget} {δ : ℝ}
    {p : Invoice x.P.dir} {j : Invoice y.P.dir} (b : Both h sat W q D d μ budget δ p j)


private lemma sharp : ∃ A, b.tile.fan.podium.Sharp b.tile.fan.K A :=
  sharp_of_climb b.right_panel b.key b.ceremony.μ_pos
    (Mount.cert b.ceremony.good sat b.ceremony.μ_pos.le b.ceremony.monic
      (fun _ z => b.good.valid.zero_chi z))

end Both

public theorem assembly [BookLaw] [Price.InitialAPI] [PodiumLaw] : Law where
  settles b := by
    intro C _ Γ f Z inp wick hz
    have l := b.left.collects b.mirrors b.west_post b.ready.left b.complete b.ask.left
    have r := b.right.collects b.mirrors.flip b.east_post b.ready.right b.complete b.ask.right
    obtain ⟨_,sharp⟩ := b.sharp
    have cover : ∀ s, b.tile.fan.Covered s
      | .X => l.1
      | .Y => r.1
    obtain ⟨_,ok,cash⟩ := b.right_panel.payout cover sharp b.ready.pos (wick.small b.mirrors) hz
    exact ⟨_,ok,l.2 cash,r.2 cash⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Facade
