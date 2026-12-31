module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Lot
public import OAI.NumberTheory.Langlands.LatticeModifications.Aglet

/-! # Unit proxy in the palette -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open DG _root_.CategoryTheory

open Emission PIT
open scoped Ac

variable {I J : Type} {K : Ac.{0}} [Tensor K]

/-- The unit palette wire at an aglet. Underlying aux after rendering
need not be unit literally; does have a passive iso via `TFun.unit`. -/
abbrev proxy (K : Ac.{0}) [Tensor K] (a : Aglet I) : Grain (fun _ : I => K) :=
  a.bed (fun _ => tUnit _)

variable (x : Lot K I) (a : Aglet I)

lemma proxy_rank (i) :
    (x.M.bench i).rank ((x.grain (proxy K a)).aux i) = 1 :=
  let b := x.M.bench i
  (b.rank_eq (b.F.iso (x.wires i).unit.symm)).trans b.rank_unit

lemma proxy_grown :
    x.hedge.Grown (x.grain (proxy K a)) ↔ x.hedge.Ready a :=
  ⟨fun h => ⟨h.usage,h.width⟩,
   fun h => ⟨h.usage,h.width,1,.of_forall (fun i => (proxy_rank x a i).le)⟩⟩

variable {x} [Serre.Available.{0}] {y : Lot K J}
variable {b : x.U.Branch y.U} {P : Projector x y b}

lemma ready_rep (g : P.Admits) (h : x.hedge.Ready a) :
    y.hedge.Ready ⟨a.w ∘ b.base,a.width⟩ :=
  (proxy_grown ..).mp (g.grown ⟨_,(proxy_grown ..).mpr h⟩)

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
