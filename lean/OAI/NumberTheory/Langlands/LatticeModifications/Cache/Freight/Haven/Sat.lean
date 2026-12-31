module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Haven.TwinBeach

/-! Moon auxiliary proxy over the core wires -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission

open Tube Atoll

variable {I J Z : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {T : Type} {l : Filter T} {H : Heart}

namespace Haven
open _root_.CategoryTheory DG

variable {x : Haven K I Z} {y : Haven K J Z}
variable {X : x.h.X ⟶ y.h.X} {k : Perch.Core X}
variable {d : Unit → ℕ}



variable (x : Haven K I Z)

/-- Over core; repetition preserves literally at the pulled-back aglet. -/
abbrev sat0 : Grain (fun _ : I => K) := x.t.moon.bed fun _ => tUnit _

abbrev proxy := x.L.lot.grain x.sat0

theorem rank_aux (i) : (x.L.M.bench i).rank (x.proxy.aux i) = 1 :=
  let b := x.L.M.bench i
  (b.rank_eq (b.F.iso (x.L.lot.wires i).unit.symm)).trans b.rank_unit

theorem proxy_grow (h : x.t.Eligible) : x.L.Grow x.proxy where
  usage := h.usage
  width := h.width
  bound := ⟨1,Eventually.of_forall fun i => (x.rank_aux i).le⟩

theorem proxy_rank :
    rank x.L.M x.U x.t.sat.box = rank x.L.M x.U x.proxy.box := by
  rw [show rank _ _ x.t.sat.box = 1 from lunar_rank ..]
  symm
  apply Tendsto.limUnder_eq
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun i =>
    ((weight_word x.L.M x.proxy.w x.proxy.aux i).trans (x.rank_aux i)).symm)


open Wharf

variable [GeneralizedBooleanAlgebra Z] (el : x.t.Eligible)

include el

theorem nudge_proxyS [TowKit] {u : x.L.Fife l H}
    {r : x.L.Rig false} (z : Calm u r.gap) :
    Nonempty (NudgeS u false x.t.sat x.proxy) :=
  z.getS false r.gap_sep.symm el.root (x.proxy_grow el) rfl x.proxy_rank

theorem nudge_proxyT [Haul.Ready] [Crosswind] {u : x.R.Fife l H}
    {r : x.R.Rig true} (z : Calm u r.gap) {q : x.R.Parcel} (hot : x.t.HotY q) :
    Nonempty (NudgeT u true x.t.sat q x.proxy q) :=
  z.getT true r.gap_sep ⟨el.root,hot⟩ (x.proxy_grow el) rfl (congrArg (· * _) x.proxy_rank)

