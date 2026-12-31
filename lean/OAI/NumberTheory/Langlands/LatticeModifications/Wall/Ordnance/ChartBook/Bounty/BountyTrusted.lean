module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Licensed
import OAI.NumberTheory.Langlands.BenchFare

/-! # From the venue wage scale to stamps -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty

open _root_.CategoryTheory DG Lab

variable {R : Roster} {S : Shape R}
  {A : Ordnance S} {σ : Type} [Finite σ]

variable {b : A.ChartBook σ} {V : Venue (orthant σ)}
  {p : b.Bounty V} {T : Tariff}


theorem Pays.valid (h : p.Pays T) (X) : Shelf.Stamp.Valid (p.stamp X) where
  blend a _ _ _ _ g₀ g₁ g₂ e := congrFun (h.blend a g₀ g₁ g₂ e) X
  rise a b _ r g _ hs := ((h.self X).compared a b r g hs).trans (one_mul _)

theorem Stable.affords (h : p.Stable T) (X) (v : V.Staffed)
    {y} (hy : (orthant σ).NN y) :
    Shelf.Stamp.Affords (p.stamp X) T y (V.P.fare (ic y) X).m :=
  ⟨orthant_nn.mp hy, (v.bench.fare_basic (by simpa [mem_ctube]) X).nonneg,
   fun a _ _ _ c => h.funds a hy c X⟩

theorem Pays.trusted (h : p.Pays T) (X) (v : V.Staffed) :
    b.Trusted (p.stamp X) :=
  have y := (orthant σ).unit_pos
  ⟨⟨h.valid X,T,_,_,y,h.affords X v y.nn⟩,h.self X⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty
