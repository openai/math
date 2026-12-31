module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Basin
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Current

/-! Earn via annual hardy switching, even if intermediate nodes not joint. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open _root_.CategoryTheory Cuisine Germs

variable {I : Type} {M : Machine I} {I' : Type} {N : Machine I'}
variable {T : Type} {l : Filter T} {H : Heart} {Z : Type}
variable [Serre.Available.{0}]

open Tide
variable {s : PIT.Station I} {A B : Finset ℕ}

abbrev Ocean (s : PIT.Station I) (x : Qty) (p : Batch M.N) :=
  ∃ y m c, Swell M s x p y m c

abbrev Bridges (s : PIT.Station I) (L : Lamps M) (A B : Finset ℕ)
    (r : Recipe s.U L Z) (wide : Qty → Prop) :=
  Switch s r wide True (Tandem s L A B)

theorem Bridges.symm {L : Lamps M} {r : Recipe s.U L Z} {wide}
    (h : Bridges s L A B r wide) : Bridges s L B A r wide :=
  h.mono (fun _ => id) id (fun _ _ => Tandem.symm)

namespace Tube
variable {a : Tube l H M}

theorem maritime {c cost : T → Qty} {p q : Parcel T M} {i : a.obj p ≅ a.obj q}
    {r : Recipe a.U a.lamps Z} {wide}
    (h : (a.seaChart s A B c).manifest.Path i)
    (b : Bridges (a.st s) a.lamps A B r wide)
    (ex : a.via.Exact)
    (sea : ∀ᶠ t in l, cost t = c t ∧ wide (c t) ∧
      Ocean (a.st s) (c t) (p t) ∧ Ocean (a.st s) (c t) (q t)) :
    Earn (a.collateral r cost p) (a.collateral r cost q) i := by
  apply Chart.earn _ h ex
  filter_upwards [sea] with t ⟨e,w,⟨_,_,_,u⟩,_,_,_,v⟩
  rw [e]
  intro j k
  apply b w u v
  refine Route.change ?_ k
  rintro _ _ x y _ ⟨f,h,e⟩
  exact .edge x y ⟨f,e,fun _ => h⟩
