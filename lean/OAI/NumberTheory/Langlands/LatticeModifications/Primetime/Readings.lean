module

public import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.Caption
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lease
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Packed
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Lap

/-!
# Reading credits and slots

A tool for EP-credit matching by reading Plate claims on valid
receipts. Unlike machines themselves, the default receipts aren't
definitionally invariant under sampling: their type depends on the
input machine, not just its value that year. Instead we aggregate
the default receipts of the rows, and exploit receipt-independence
of the resulting Era credit.

No Era program assumed here.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Primetime

set_option autoImplicit false

open Cuisine PIT Supply Cube Filter
open scoped Ac Topology

section
open Sleeve

variable {I J : Type} {M : Machine I} {W : UFrame J} {N : J → Type} {w : Woof I W N}
  {s : Station I} {m : I → Marker} {E : Battery M} {c : ℝ}

lemma swell {A : I → Tokens} {x : Qty} (slot : Slot s A m x E c) :
    Swell M s x (.word A E) (fun _ => x) m c :=
  Quest.sticker_swell slot.lit slot.fare slot.tends

private lemma slot_iff {A : I → Tokens} {x : Qty}
    (hw : w.Holds s.U) (pad : 0 ≤ s.pad) (slot : Slot s A m x E c) (d : J → ℝ) :
    ∀ᶠ j in W.f, Tendsto (w.read (Quest.Mass s m E) j) (w.inner j).f (𝓝 (d j)) ↔
      Slot (w.station s j) (w.read A j) (w.read m j) x (w.battery E j) (d j) := by
  filter_upwards [Quest.sticker_row hw pad slot.lit slot.fare, hw.iff.mp slot.fare]
    with j lit fare
  exact ⟨fun h => ⟨lit,fare,h⟩, fun s => s.tends⟩

lemma slot_rows {A : I → Tokens} {x : Qty}
    (hw : w.Holds s.U) (pad : 0 ≤ s.pad) (slot : Slot s A m x E c) :
    ∃ d : J → ℝ, Tendsto d W.f (𝓝 c) ∧ ∀ᶠ j in W.f,
      Slot (w.station s j) (w.read A j) (w.read m j) x (w.battery E j) (d j) := by
  obtain ⟨d,lim,rows⟩ := Quest.temper_rows hw slot.tends
  exact ⟨d,lim,(eventually_congr (slot_iff hw pad slot d)).mp rows⟩

lemma packed_rows {n : ℕ} {Y : Fin n → I → Tokens} {P : Battery M}
    {f : ∀ j, StepOp (Y j) P} {A : Vtx n → I → Tokens} {x : Vtx n → Qty}
    (hw : w.Holds s.U) (pad : 0 ≤ s.pad) (box : Packed s f A m x E c) :
    ∃ d : J → ℝ, Tendsto d W.f (𝓝 c) ∧ ∀ᶠ j in W.f,
      Packed (w.station s j) (w.steps f j) (fun v => w.read (A v) j) (w.read m j) x
        (w.battery E j) (d j) := by
  obtain ⟨d,lim,rows⟩ := Quest.temper_rows hw (box.slot ⊥).tends
  refine ⟨d,lim,?_⟩
  filter_upwards [rows, eventually_all.mpr (fun v => slot_iff hw pad (box.slot v) d),
    hw.iff.mp box.paves, hw.iff.mp box.diamond] with j cost slots p q
  exact ⟨fun v => (slots v).mp cost, p, q⟩

end

open Tide

variable {J : Type} {N : J → Type} (W : UFrame J) (V : ∀ j, UFrame (N j))
  {M : Machine (Sigma N)}

local notation "U" => W.bind V
local notation "π" => UFrame.Reindex.id (W.bind V)

private def rolls (a : Batch M.N) : Receipts M a :=
  fun i j =>
    let d := Office.forms ((sample π).machine M i.1) (snippet π a i.1) i.2 j
    ⟨d.root, d.rest, d.fee⟩

private theorem rolls_valid {a : Batch M.N}
    {r : Receipts M a} (hr : r.Valid U) :
    (rolls W V a).Valid U := by
  filter_upwards [hr] with i hi
  intro j
  let row := (sample π).machine M i.1
  let s : Slip row i.2 := ⟨(r i j).root,(r i j).rest,(r i j).fee⟩
  let A := word ((a i).term j)
  have v : s.Valid A := ⟨(hi j).principal,(hi j).rest,(hi j).mint⟩
  have g : (Office.file row i.2 A).Valid A := by
    exact Classical.epsilon_spec
      (show ∃ s : Slip row i.2, s.Valid A from ⟨s, v⟩)
  exact ⟨g.principal, g.rest, g.mint⟩

variable [Serre.Available.{0}]

theorem settles_claim {p : Lamps M}
    (a : Batch M.N) (P : Plate p)
    (S : Sb (meal U p a))
    (valid : ∃ r : Receipts M a, r.Valid U)
    (alt : ∀ r : Receipts M a, r.Valid U →
      (mesa U (fun i => (p i).H) (glow p a)).vote (P.claim r) = S) :
    Settles (fun i => (p i).H) π (glow p a) S
      (fun j => (island (fun i => (p i).H) π (glow p a) j).vote
        (((sample π).plate P j).claim
          (Office.forms ((sample π).machine M j) (snippet π a j)))) := by
  obtain ⟨r,g⟩ := valid
  refine ⟨_, alt _ (rolls_valid W V g), tendsto_const_nhds.congr ?_⟩
  intro j
  exact (dist_self _).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Primetime
