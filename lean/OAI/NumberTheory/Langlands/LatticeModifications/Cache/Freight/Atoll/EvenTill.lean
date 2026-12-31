module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Atoll.Drift
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Haul

/-! Same width and same mass license a drift. -/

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


variable {R : Region (x.machine m)} {v' : Grain (x.machine m).N}
    {p' : Packet (x.resize A) U F m}

abbrev tollWeight (_ : Atoll x U m F G A B r lx ly)
    (v : Grain (x.machine m).N) (p : Packet (x.resize A) U F m) :=
  rank (x.machine m) U v.box * rank (x.machine m) U p.val.box

theorem even_till [Haul.Ready] [Crosswind] (bank : BankZone U R)
    (k : Aboard (m.station U F) (x.lamp m))
    (grow : (garden (x.resize A) U F m).Grown v)
    (grow' : (garden (x.resize A) U F m).Grown v')
    (hot : lx (b.size v p)) (eq : b.size v p = b.size v' p')
    (mass : b.tollWeight v p = b.tollWeight v' p') :
    Nonempty (b.Drift R v p v' p') := by
  have d : ∀ v p, (garden (x.resize A) U F m).Grown v → lx (b.size v p) →
      ∃ y, Swell _ (m.station U F) (b.size v p) (b.box v p) y
        (permanent x U F m).mark (b.tollWeight v p) :=
    fun _ _ g h => ⟨_, (b.left.flight b.stamped.left (b.left.reset g (b.wl h))).swell⟩
  obtain ⟨_, h⟩ := d _ _ grow hot
  obtain ⟨_, g⟩ := d _ _ grow' (eq ▸ hot)
  rw [← eq, ← mass] at g
  obtain ⟨_,e,u⟩ := lanyard k (Haul.Ready.law k).horizontal
    b.left.setup.stamp.1.inked bank h g
  exact ⟨_, eq, e, u⟩

