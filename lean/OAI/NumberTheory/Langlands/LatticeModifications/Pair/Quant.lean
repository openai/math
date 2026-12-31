module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.QuantAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Scope
public import OAI.NumberTheory.Langlands.BUP.UltraAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Single
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Oratorio.Tape.Playback

/-! Linear estimates. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open Oratorio Filter

private theorem players [Serre.Available.{0}] [BUP.Law] [ScopeAPI]
     (s t : Format) [Finite s.Label] :
    ∀ᶠ M in atTop, ∀ (v : Venue) (x : Player v s) (y : Player v t), Estimates x.x y.x M := by
  filter_upwards [bill s,Tape.output s t,receiver s t,stereo s t,echo s t]
    with M bc bo br bs be v x y
  constructor
  · intro χ a U u e p hp n f h
    exact bc ⟨v,x,⟨p,χ,hp⟩,e,n,a,U,u,f,h⟩
  · intro ψ d u e q h a b c
    exact bo ⟨v,x,y,⟨q,ψ,h⟩,d,e,a,b,u,c⟩
  · intro χ ψ d u e q h z charge bound a b c hz
    let r : Receiver s t := ⟨⟨v,x,y,⟨q,ψ,h⟩,d,e,a,b,u,c⟩,χ,charge,bound,z,hz⟩
    exact r.read (br r)
  · intro χ ψ d u e p q hq hp a l r f
    exact bs ⟨⟨v,x,y,⟨q,ψ,hq⟩,d,e,a,r,u,f⟩,⟨p,χ,hp⟩,l⟩
  · intro χ ψ d d' e e' p q hp hq a l r a' l' r' c
    exact be ⟨v,x,y,⟨p,χ,hp⟩,⟨q,ψ,hq⟩,d,e,a,l,r,d',e',a',l',r',c⟩

public theorem quantAPI [Serre.Available.{0}] [BUP.Law] [ScopeAPI] : QuantAPI where
  bound s t := by
    by_cases f : Finite s.Label
    · obtain ⟨M,n,h⟩ := ((eventually_ge_atTop 0).and (players s t)).exists
      refine ⟨M,n,?_⟩
      rintro S _ _ _ _ ⟨X,w,i⟩ ⟨Y,z,j⟩ x y hx hy
      obtain ⟨A,_,a⟩ := hx.projects.enhanced
      obtain ⟨B,_,b⟩ := hy.projects.enhanced
      change A.triCat = X at a
      change B.triCat = Y at b
      subst X
      subst Y
      exact h ⟨S⟩ ⟨A,w,i,x,hx⟩ ⟨B,z,j,y,hy⟩
    · refine ⟨0,le_rfl,?_⟩
      intro _ _ _ _ _ _ _ _ _ hx
      exact (f hx.projects.ok.finite).elim
  unique := Single.unique

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
