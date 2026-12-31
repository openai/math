module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Layout
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age

/-!
# Changing the layout at year stations

Age license persists after any year-dependent resize with valid layouts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission
open Filter ArithmeticShtukas.Galley

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Script} {T : Theme I}

namespace Year
variable (x : Year K S)

@[instance_reducible]
def resize (r : Layout x.bench.S) : Year K S := {
  x with
  rolesSeed := r.rolesSeed
  rolesTest := r.rolesTest
  regionSeed := r.regionSeed
  regionTest := r.regionTest
}

theorem Stocks.resize {x : Year K S} {p : x.Buttons}
    (h : x.Stocks p) (r : Layout x.bench.S) : (x.resize r).Stocks p :=
  ⟨h.stock, h.rank, h.covers, h.replicate⟩

end Year

namespace Years

abbrev Layouts (x : Years K T) := ∀ i, Layout (x i).bench.S

abbrev resize (x : Years K T) (r : x.Layouts) : Years K T := fun i => (x i).resize (r i)

variable {x : Years K T} {p : x.Buttons} {U : UFrame I}
variable {s : ℕ → ℕ} {m : T.Records} {F : Supply.Face}

theorem HighSun.resize (h : x.HighSun U p s m F) (r : x.Layouts) :
    (x.resize r).HighSun U p s m F :=
  fun w hw => ⟨(h w hw).axis, (h w hw).license⟩

theorem Equipped.resize (h : x.Equipped U p) (r : x.Layouts)
    (hr : ∀ᶠ i in U.f, (r i).Valid) :
    (x.resize r).Equipped U p where
  scenery := {
    rolesSeed := ⟨8, hr.mono fun _ v => v.rolesSeed⟩
    rolesTest := ⟨8, hr.mono fun _ v => v.rolesTest⟩
    roles_disjoint := hr.mono fun _ v => v.roles_disjoint
    regionSeed := hr.mono fun _ v => v.regionSeed
    regionTest := hr.mono fun _ v => v.regionTest
    region_disjoint := hr.mono fun _ v => v.region_disjoint
    aux := h.scenery.aux
  }
  lamp := h.lamp
  stocks := h.stocks.mono fun i v => v.resize (r i)
  roomy := {
    roles := ⟨8, hr.mono fun _ v => v.roles_room⟩
    region := hr.mono fun _ v => v.region_room
  }

theorem Age.resize {d} (h : x.Age U p s d F m) (r : x.Layouts)
    (hr : ∀ᶠ i in U.f, (r i).Valid) :
    (x.resize r).Age U p s d F m :=
  ⟨h.toEquipped.resize r hr, h.nonempty, h.decks, h.sound, h.bright, h.sun.resize r⟩

end Years
end OAI.NumberTheory.Langlands.LatticeModifications.Emission

