module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Waltz
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Customs
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Queue
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Almanac.Swings.SwingLaw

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

variable [Crossing R.p R.k R.n R.E]
  [ReelBase R] [ReelLegend R] [ReelLegible R] [R.Valid] {k : Kollege}

lemma Ballroom.swings (h : Ballroom R k)
    (home : ∀ [Subsingleton R.I], HomeAPI R) :
    (charged R).Swings k := by
  constructor
  intro S r z A B hd ac a b m ex σ τ ρ _ _ _ dA dB hdA hdB E g f meet j e n x lo hi l t
  have := a.unary
  have := home
  obtain ⟨q,li,hq⟩ := Years.common
    (charge_imports b hdB hdB (takes_itself dB) l)
    (charge_imports a hdA hdA (takes_itself dA) t)
  obtain ⟨_,k,r',ri,et,em,el⟩ :=
    ((h z A B ac a b m ex hdA hdB meet q).and hq).exists
  obtain ⟨Y,Q,p,u,w⟩ := k r' et em el
  have sl := HomeAPI.post b.body hdB q.2.1 q.2.2 z.i Unit
  have sr := HomeAPI.post a.body hdA r'.2.1 r'.2.2 z.i Unit
  exact (w.compare j e x).duets B w.valid a.portrait
    ((w.left.ferries sl w.valid _).relay li)
    ((w.right.ferries sr w.valid _).relay ri)

end WT
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
