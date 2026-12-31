module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Lanyard
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Eclipse

/-! Glide at level neutral. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

open Cuisine

theorem Level.even [TowKit] {s : PIT.Station I} {L : Lamps M} (k : Aboard s L)
    {p q} {f : Tape M p q} {x m}
    (l : Level s x m p q) (g : f.Glides s.U) : Even s L x m f := by
  refine ⟨l,?_⟩
  obtain ⟨y,z,_,h,j,e⟩ := l.years
  have u : Libration.Phase (M := M) s m ⟨p,x,y,()⟩ ⟨q,x,z,()⟩ :=
    ⟨h.marked,j.marked,⟨_,h.mass,j.mass⟩,h.white,rfl,e⟩
  exact (u.glides k g).1

