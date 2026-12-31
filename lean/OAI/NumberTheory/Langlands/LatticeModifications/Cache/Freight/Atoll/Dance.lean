module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Atoll.Waltz
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Leap
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plotter

/-! Moon waltz through root vertices. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] {S : Theme I} [Serre.Available.{0}]
variable {x : Years K S} {U : UFrame I} {m : S.Records} {F G : Face}
variable {A B : x.Layouts} {T : Type} {l : Filter T} {H : Heart} {Z : Type}

namespace Atoll
variable {r : Recipe U (x.lamp m) Z} {lx ly}
variable {a : Flute (x.resize B) U G m l H}
variable {b : Atoll x U m F G A B r lx ly}
variable {s t : Stamp (x.machine m)}
variable {v w : Grain (x.machine m).N} {p : Packet (x.resize A) U F m}
variable {q : T → Qty}


omit [Serre.Available] in
theorem lunar_rank {M : Machine I} (U : UFrame I) (j : Aglet I) :
    rank M U (j.root M).box = 1 :=
  rank_unit M U

def FluteOpen (a : Flute (x.resize B) U G m l H) :=
  ∀ ⦃v w⦄ ⦃f : Shoot (x.machine m) v w⦄,
    (garden (x.resize B) U G m).Legal f → a.ok f

variable {j j' : Aglet I} {R : Region (x.machine m)}
variable {s₀ : Tour (Leap (x.machine m)) j j'}

abbrev lunarWaltz (nodes : s₀.Nodes (fun i => (garden (x.resize B) U G m).Ready i ∧
      i.width = j.width)) (rises : s₀.All fun f => f.Rises U R)
    (le : ∀ᶠ i in U.f, R i ≤ (garden (x.resize B) U G m).region i) (o : FluteOpen a) :
    Waltz a R (j.root _) (j'.root _) where
  path := s₀.map Leap.jump
  orbit := (s₀.all_map ..).mpr (nodes.mono fun _ h =>
    ⟨⟨h.1.1.root,h.1.2.symm,(lunar_rank U j).trans (lunar_rank _ _).symm⟩,
     ⟨h.2.1.root,h.2.2.symm,(lunar_rank U j).trans (lunar_rank _ _).symm⟩⟩)
  rises := (s₀.all_map ..).mpr rises
  ok _ := (s₀.all_map ..).mpr (rises.mono fun _ h => o ((h.spectate _).legal rfl le))

theorem sameWaltz {w' : Grain (x.machine m).N}
    (board : a.Boards R) (bank : BankZone U R)
    (old : a.tube.seed w) (new : a.tube.seed w')
    (ag : w.ag = w'.ag)
    (eq : rank (x.machine m) U w.box = rank (x.machine m) U w'.box) :
    Nonempty (Waltz a R w w') := by
  have step : ∃ f : Shoot (x.machine m) w w', f.Rises U R := by
    change ∃ f : Shoot (x.machine m) (w.ag.bed w.aux) (w'.ag.bed w'.aux), f.Rises U R
    rw [ag]
    exact Shoot.rises_wire bank _ _ _
  obtain ⟨f,h⟩ := step
  refine ⟨.atom f, ⟨⟨old,rfl,rfl⟩,new,congr_arg Aglet.width ag,eq⟩,h,?_⟩
  intro p
  change a.ok (haul p f)
  exact board ag ((shoot_uses _).mpr (h.spectate _).supported)

