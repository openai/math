/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Tunnel.Deck


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open NSA Growth Igneous Square HX
set_option synthInstance.maxSize 4096


namespace Square.Station

variable (c : Station) {s : Slot}

theorem dim_X {s} (hs : c.Live s) : (c.X s).dim = c.G.res s.mu :=
  c.dim_V hs.mu

theorem volumeUnit_X_eq_dim (hs : s.Good c.u) : (c.X s).volumeUnit = (c.X s).dim :=
  (c.X s).volumeUnit_eq (by rw [c.dim_X (by trop)]; rtrop)

theorem volumeUnit_X (hs : s.Good c.u) : (c.X s).volumeUnit = c.G.res s.mu :=
  (c.volumeUnit_X_eq_dim hs).trans (c.dim_X (by trop))

end Square.Station

namespace Archive

variable (z : Archive)

theorem unit_Z : z.Z.unit = z.main.G.res hiSlot.mu :=
  z.main.volumeUnit_X z.main_slots

@[simp] theorem mass_Z : z.Z.mass = 1 :=
  HX.Obj.mass_volView _ _ (z.main.volumeUnit_X_eq_dim z.main_slots)

theorem unit_Zg : z.Zg.unit = z.main.G.res hiSlot.mu := z.unit_Z

@[simp] theorem mass_Zg : z.Zg.mass = 1 :=
  HX.Obj.mass_volView _ _ (z.main.volumeUnit_X_eq_dim z.main_slots)

variable {s : Slot}

theorem unit_stageView (hs : s.Good z.main.u) : (z.stageView s).unit = z.main.G.res s.mu :=
  z.main.volumeUnit_X hs

theorem mass_stageView (hs : s.Good z.main.u) : (z.stageView s).mass = 1 :=
  HX.Obj.mass_volView _ _ (z.main.volumeUnit_X_eq_dim hs)

theorem unit_High : z.High.unit = z.main.G.res hiSlot.mu := z.unit_stageView z.main_slots

@[simp] theorem mass_High : z.High.mass = 1 := z.mass_stageView z.main_slots

end Archive
end OAI.NumberTheory.RankCircuits
