module
public import OAI.NumberTheory.Langlands.PierLaw
public import OAI.NumberTheory.Langlands.Reservoir.Yard

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir
open scoped Ac

open LatticeModifications PIT DG Filter
variable {I D : Type} [AddCommGroup D] {R : River I} {b : R.Boat}
  {H : Hedge b.M} {eff : D → Prop}

local notation "U" => H.st.U
local notation "G" => H.grove.seeds eff

open _root_.CategoryTheory
variable {E : DGCat.{0}} [Stable E]


variable {y : (H.grove.seeds eff).Rep E.Obj} {Q : Price E.triCat}

lemma Pier.slot {w d : ℝ} {x : (G).Obj} {T : E.Obj} {q : y.obj x ⟶ T}
    (s : Pier (C := E.triCat) y w d x q) (k : H.Oar) (Q : Price E.triCat) :
    Slot y Q d x q :=
  fun _ e => (s.cuff k e).sluice Q.toCuts

variable [Serre.Available.{0}] [Brew]

open Topology in
theorem Sails.flood {w : Width} (h : Sails w y)
    (r : Rivet y) (k : H.Oar) (x : (G).Obj)
    (s : Breakwater (C := E.triCat) y w) (i : Island y Q x)
    (p : ℝ) (bnd : ∀ᶠ t in 𝓝 p, Q.Ioc t (t+1) (y.obj x)) :
    Fed (h.feed k x) Q p (Q.Z (y.obj x)) where
  band := bnd.mono fun _ h a => ⟨i.high a h.1, i.low a h.2⟩
  charge := i.charge
  test d hd a := by
    obtain ⟨T, q, g⟩ := s _ d.2 hd (Hedge.loaded x a)
    exact ⟨T, q, h.flows k x a (g.slot k Q),
      g.charge r k s d.2 hd (bnd.mono fun _ h => ⟨i.high a h.1, i.low a h.2⟩)⟩

end OAI.NumberTheory.Langlands.Reservoir
