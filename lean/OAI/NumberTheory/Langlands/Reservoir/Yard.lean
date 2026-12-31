module
public import OAI.NumberTheory.Langlands.Reservoir.Timber
public import OAI.NumberTheory.Langlands.Reservoir.Aqueduct
import OAI.NumberTheory.Langlands.UFrame.BasinPeriod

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

variable (y : (H.grove.seeds eff).Rep E.Obj) (Q : Price E.triCat)

/-- Vertex Island: phase window inheritance and charge scaling under loading. -/
structure Island (x : (G).Obj) : Prop where
  high (a : H.thread) {p} : Q.High p (y.obj x) → Q.High p (y.obj (Hedge.loaded x a))
  low (a : H.thread) {p} : Q.Low p (y.obj x) → Q.Low p (y.obj (Hedge.loaded x a))
  charge (a : H.thread) : Q.Z (y.obj (Hedge.loaded x a)) = Bench.Thread.wt a • Q.Z (y.obj x)

/-- An arrow realizing all period-edge quotient presentations at a vertex. -/
@[expose] def Slot (d : ℝ) (x : (G).Obj) {T : E.Obj} (q : y.obj x ⟶ T) :=
  ∀ e, Anchor d x e → Q.Sluice (y.map e) q

/-- Shorter vertex targets available at all depths. -/
@[expose] def Harbor (w : Width) :=
  ∀ d : Width, d ≤ w → ∀ x, ∃ (T : E.Obj) (q : y.obj x ⟶ T),
    Slot y Q d x q ∧ Q.Z T = ((d : ℝ) / w) • Q.Z (y.obj x)

variable [Serre.Available.{0}] [Brew]

structure Sails (w : Width) (y : (G).Rep E.Obj) : Prop where
  good (k : H.Oar) (x : (G).Obj) : (River.Boat.craft k x).Launch w (C := E.triCat) y

namespace Sails
variable {y Q} {w : Width} (h : Sails w y) (k : H.Oar) (x : (H.grove.seeds eff).Obj)

abbrev feed : Feed U R.P w E := (h.good k x).mine

lemma flows {d : ℝ} (a : H.thread) {T : E.Obj} {q : y.obj (Hedge.loaded x a) ⟶ T}
    (s : Slot y Q d (Hedge.loaded x a) q) :
    Flows (h.feed k x) Q d a q := by
  obtain ⟨f, hf, g⟩ := anchor_cast k x d a
  exact ⟨f, (U).period_shaft R.P a a f hf, s _ g⟩

open Topology in
theorem fed (s : Harbor y Q w) (i : Island y Q x)
    (p : ℝ) (bnd : ∀ᶠ r in 𝓝 p, Q.Ioc r (r+1) (y.obj x)) :
    Fed (h.feed k x) Q p (Q.Z (y.obj x)) where
  band := bnd.mono fun _ h a => ⟨i.high a h.1, i.low a h.2⟩
  charge := i.charge
  test d hd a := by
    obtain ⟨T, q, j, e⟩ := s d hd (Hedge.loaded x a)
    exact ⟨T, q, h.flows k x a j, e⟩

end Sails
end OAI.NumberTheory.Langlands.Reservoir
