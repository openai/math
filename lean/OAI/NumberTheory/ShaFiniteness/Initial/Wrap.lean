module
public import OAI.NumberTheory.ShaFiniteness.Initial.Cutting
public import OAI.NumberTheory.ShaFiniteness.Initial.Dyad
public import OAI.NumberTheory.ShaFiniteness.Initial.Projection

/-!
# Paying to rebind
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX Filter OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096
open Play (lip)

namespace World
variable (u : World) {s t : Stamp}

theorem cloth (h : t ≤ s) : (u.old s).Cloth (u.old t) (u.res s t) where
  src := (u.tile s).olden
  tgt := (u.tile t).olden
  surj := u.res_surj h
  act := u.res_act h
  spec w v := ⟨_, u.spec_sep h w w v, (u.onto h v).sends, (u.onto h v).lift⟩

theorem wrap (p : u.Paid) (t) : Nonempty (u.Wrap t) := by
  obtain ⟨s, h, dyad, bound⟩ := u.thicken t
  have fee (w) : ((u.old s).copies w).Fee ((u.old t).sep w)
      ((u.res s t).comp (u.old s).branches)
      (ceiling u.κ t + ceiling u.κ s) :=
    without_expected_type
      (u.res_fee h w).comp ((u.tile s).fee_row p dyad w)
  obtain ⟨d⟩ := (u.cloth h).dress (fun w => (fee w).rational)
  refine ⟨s,h,d,(d.mass (fee 0)).trans ((add_le_add (u.tile t).upper_zero le_rfl).trans ?_)⟩
  linarith

theorem cutting (p : u.Paid) : ∃ x : Cutting, x.toWorld = u :=
  ⟨⟨u, fun s => (u.wrap p s).some⟩, rfl⟩

end OAI.NumberTheory.ShaFiniteness.Init.World
