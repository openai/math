module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Extension.Raw
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Starlight.Fuel

/-!
# Annual boosts for starlight
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Extension
open Pair.Illum
open scoped Ac

variable {f : Starlight} (e : Extension f.W)

@[implicit_reducible]
def boost : Boost f.y.lamp :=
  letI := f.t.qLinear_expansion
  letI := f.tight.sound_contract
  e.rankBoost f.t.contract f.tight.prepared_contract

theorem covers {r s : f.T.Region} (hr : e.Marked r s) {X Y : f.B.N}
    (g : Mor (e.boost.eval X) (e.boost.eval Y)) :
    e.boost.covers r s g ↔ e.V.stored.Supports (e.seed r) (X := f.t.contract X) (Y := f.t.contract Y) g :=
  letI := f.t.qLinear_expansion
  letI := f.tight.sound_contract
  e.rankBoost_covers _ _ hr g

theorem supports_compl {r s : f.T.Region} (hr : e.Marked r s) (d : Disjoint r s)
    {X Y : f.B.N} {g : f.B.Arr X Y} (h : f.B.s.Supports s g) :
    e.V.stored.Supports (e.seed r)ᶜ (e.boost.map g) :=
  hr d ((f.W.supports_pull_transport f.t.contract ..).mp h)

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Extension
