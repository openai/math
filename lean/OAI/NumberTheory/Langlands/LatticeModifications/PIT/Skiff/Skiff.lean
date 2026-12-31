module
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge.Oar

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open scoped Ac

open Supply DG Filter Bench
variable {I D : Type} {M : Machine I}

structure Skiff (I D : Type) where
  w : I → Tokens
  width : Col → ℚ
  yaw : D

namespace Skiff
variable (v : Skiff I D)

abbrev grain {N : I → Ac.{0}} (X : ∀ i, N i) : Grain N := ⟨v.w, v.width, X⟩

structure Trim (H : Hedge M) : Prop where
  usage : Usage H.st.U H.st.K H.st.F H.roles v.w
  width : HasWidth H.st.U H.st.F v.w v.width

theorem trim {H : Hedge M} {X} (h : H.Grown (v.grain X)) : v.Trim H :=
  ⟨h.usage, h.width⟩

namespace Trim
variable {v} {H : Hedge M} (h : v.Trim H)
variable [AddCommGroup D] (eff : D → Prop)
local notation "G" => H.grove.seeds eff

abbrev «with» (X : H.thread) : (G).Obj :=
  (⟨v.grain X.1, h.usage, h.width, X.2⟩, v.yaw)

abbrev row (o : H.Open) (X Y : H.thread)
    (f : Thread.Arr X Y) (hf : Thread.Supported H.region f) :
    (G).edge (h.with eff X) (h.with eff Y) :=
  o.static eff (h.with eff X).1 (h.with eff Y).1 rfl f hf _

end Trim
end Skiff
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
