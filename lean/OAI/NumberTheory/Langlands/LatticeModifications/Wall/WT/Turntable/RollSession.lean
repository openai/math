module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Turntable
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Room
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Almanac.Rolls.RollLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.HomeHall
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Queue

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT

open AG Mint Lamp Ordnance Filter Setting Lab Plaques

variable {R : Roster} {S : Shape R} {A : Ordnance S}
  {σ τ α β : Type} [Finite σ] [Finite τ]
  {d : Dial S σ} {D : Dial S τ}
  {a b : ℕ} {q r : Eon} {i : R.I} {j : ℕ}

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  [CarryAPI R.toGround]

variable [ReelBase R] [ReelLegend R] [ReelLegible R]
  [R.Valid] [ReelWarm R] [MarketAPI.{1} R]

lemma Turntable.rolls (h : Turntable R)
    (crown : ∀ S : Shape R, CrownAPI S)
    (home : ∀ [Subsingleton R.I], HomeAPI R) :
    (charged R).Rolls := by
  constructor
  intro S r A B a b m σ τ _ _ dA dB hdA hdB f inc i u v g j e n x lo hi l k
  have := crown S
  have := a.unary
  have := home
  obtain ⟨q,_,s,rfl⟩ := l
  obtain ⟨y,bl,ri,p,d,rep⟩ := ((bright_years _).and
    ((charge_imports a hdA hdA (takes_itself dA) k).and
      (h r A B a b m hdA hdB inc i u v g le_rfl q))).exists
  have sl := HomeAPI.post b.body hdB q.2.1 q.2.2 i Unit
  have sr := home_hall a hdA (i := i) y.2.1 y.2.2 bl
  have li := (d.ferries sl sr.valid _).imports s
  refine Post.Tunes.duets B (sr.scale _ ?_) sr.valid a.portrait li ri
  rw [rep, map_smul]

end WT
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
