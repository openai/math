module

public import OAI.NumberTheory.ShaFiniteness.Rebuild.Pack
public import OAI.NumberTheory.ShaFiniteness.Rebuild.Interval

/-!
# Bin intervals in a pack
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Filter Topology
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} [TapeTheory]

namespace Pack

variable (P : Pack D)

theorem good_lo : P.Good P.lo := fun i => (P.b i).good_lo
theorem good_hi : P.Good P.hi := fun i => (P.b i).good_hi

@[simp] theorem valid_nil : P.Valid [] := ⟨History.at_nil _,History.on_nil _⟩

@[simp] theorem cost_run (B i) : (P.run B i).cost = B.cost :=
  History.cost_instCut ..

variable {P} {X Y : P.Cuts} {B : P.Hist} {m : Move D.K P.Cuts}

theorem Bounded.good (h : P.Bounded X) : P.Good X := fun i => (h.fine i).good

theorem Good.inf (h : P.Good X) (k : P.Good Y) : P.Good (X ⊓ Y) :=
  fun i => (h i).inf (k i)

theorem Good.sup (h : P.Good X) (k : P.Good Y) : P.Good (X ⊔ Y) :=
  fun i => (h i).sup (k i)

namespace Valid

theorem head (h : P.Valid (m :: B)) : P.Bounded m.X := h.bounded.head

theorem tail (h : P.Valid (m :: B)) : P.Valid B :=
  ⟨h.active.tail,h.bounded.tail⟩

theorem run (h : P.Valid B) (i) : (P.b i).Valid (P.run B i) :=
  ⟨(History.at_instCut ..).mpr h.active,
    (History.on_instCut ..).mpr (h.bounded.imp fun _ hx => hx.fine i)⟩

end Valid
end Pack
end OAI.NumberTheory.ShaFiniteness
