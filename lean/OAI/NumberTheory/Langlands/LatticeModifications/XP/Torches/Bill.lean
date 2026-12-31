module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Boiler

/-! # Horizontal paid bill and seed map from bare -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP.Torches

open Supply PIT Emission

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {p : ∀ i, Lamp (x i).bench}
variable (t : Torches x p) (U : UFrame I) (F : Face) (a : ℚ) (m : T.Records)

@[instance_reducible]
def bill : Playbill (x.machine m) ℚ (Option F) where
  edict := t.decree U F a m
  reader := (t.office F a m).reader U
  grove := ((x.stage U).bill F m).grove
  stamp := ((x.stage U).bill F m).stamp

abbrev scene := (t.bill U F a m).scene (wedge F a).cone
abbrev venue (c : Seal.Mode) := (t.scene U F a m).sec c

def entrance : (x.scene U F m).seed.Map (t.scene U F a m).seed :=
  (DG.Graph.Map.id _).box (relief.reindex 0 (fun _ _ => le_rfl))

/-- Seeds that differ at most in their yaw. -/
def twins (v v' : (t.scene U F a m).seed.Obj) : Prop :=
  v.1 = v'.1

end OAI.NumberTheory.Langlands.LatticeModifications.XP.Torches
