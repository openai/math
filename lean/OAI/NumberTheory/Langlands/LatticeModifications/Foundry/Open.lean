module

public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.Outcome
public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.Shop.Official

/-!
# Outcome shell and shop
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

open Supply Dust

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S} {W : WireSys B.N}

open Fabric

namespace Foundry

variable (g)

def result (x : Tailor W) : Outcome g W x.a x.wire :=
  Classical.epsilon fun s => s.Good (spots x)

def board : g.Pinboard where
  flag := g.pinFlag
  peg₀ x := (g.result x).pin

def showroom : g.Shop where
  glaze := g.glass
  chart0 x := (g.result x).card

def complete : Prop :=
  ∀ {W : WireSys B.N} (x : Tailor W), x.Conductive → W.op.mass = g.rank →
    ∃ s : Outcome g W x.a x.wire, s.Good (spots x)

namespace complete

variable {g} (h : g.complete)
include h

theorem result_good {x : Tailor W} (c : x.Conductive) (m : W.op.mass = g.rank) :
    (g.result x).Good (spots x) :=
  Classical.epsilon_spec (h x c m)

theorem pinned : g.pinboard.Good := by
  suffices hp : g.board.Good from fun {_} x =>
    Classical.epsilon_spec (p := Pinboard.Good) ⟨_, hp⟩ x
  intro W x c m w p hp
  have a := (h.result_good c m).pins w p hp
  exact ⟨a.idem, a.range, a.ker⟩

omit h in
theorem mass_eq {x : Tailor W} (s : (x.actor g.showroom).Staffed) :
    W.op.mass = g.rank := by
  funext X
  obtain ⟨v⟩ := x.a.nonempty
  have e := (x.special v).rk_sp (⊤ : W.op.pred X)
  rw [(x.special v).sp_top] at e
  exact e.symm.trans (((x.port v).mass_eq X).trans ((x.a.rank v _).trans (s.rank X)))

theorem key {x : Tailor W} (c : x.Conductive) (s : (x.actor g.showroom).Staffed) :
    x.Key g.showroom :=
  have k := h.result_good c (mass_eq s)
  {
    shiny := {
      toStaffed := s
      valid := fun _ hr => (k.card hr).valid
      flat := fun _ hr => (k.card hr).flat
      firm := fun _ hr => (k.card hr).firm
      agrees := fun _ => k.agree
      positive := fun _ A hr _ => (k.card hr).positive A
      negative := fun _ j hr => (k.card hr).negative j
    }
    ker := fun v _ A hr _ => (k.card hr).ker v A
    mark := fun v _ j hr => (k.card hr).mark v j
  }

theorem opens (t : UniversalTransverse g.rank) (u : UniversalTransverse g.mass) :
    g.showroom.Official :=
  ⟨h.key, t, u, h.pinned⟩

end complete

end Foundry

end OAI.NumberTheory.Langlands.LatticeModifications
