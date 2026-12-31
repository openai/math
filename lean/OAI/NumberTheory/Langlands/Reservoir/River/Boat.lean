module
public import OAI.NumberTheory.Langlands.Reservoir.River
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge.Oar
public import OAI.NumberTheory.Langlands.Reservoir.Canoe

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir
open scoped Ac

namespace River
open LatticeModifications Bench Filter
variable {I : Type} (R : River I) (U : UFrame I)

open PIT Supply

/-- Machine data in the static-width vertical station. -/
structure Boat where
  grades (i) : Graded (R.bench i).N Grade
  mask : I → Type := fun _ => Unit
  [finite (i) : Finite (mask i)]

namespace Boat
attribute [instance] finite
variable {R} (b : R.Boat)

abbrev M : Machine I where
  bench := R.bench
  R := b.grades
  Mask := b.mask

variable {b} {H : Hedge b.M}
  {D : Type} [AddCommGroup D] {eff : D → Prop}

abbrev craft [Serre.Available.{0}] [Brew] (k : H.Oar)
    (x : (H.grove.seeds eff).Obj) :
    Canoe H.st.U R.P (H.grove.seeds eff) where
  obj := Hedge.loaded x
  send := k.edge x

end Boat
end River
end OAI.NumberTheory.Langlands.Reservoir
