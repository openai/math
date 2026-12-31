module

public import OAI.NumberTheory.Langlands.LatticeModifications.Film.Codec
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face.FaceLab


/-! Watching successive growth. -/

public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Parade

open Supply Film Lab

theorem peek_comp {f g : Face} (h : f ⊆ g) (w : Face) (p) :
    watch (f.route g) (watch (g.route w) p) = watch (f.route w) p := by
  refine rune_ext fun l => ?_
  rw [← Face.route_comp f g w h, runeAt_watch, runeAt_watch, runeAt_watch,
    List.map_map]
  rfl

theorem peek_self (f : Face) (p) :
    watch (f.route f) p = p := by
  refine rune_ext fun l => ?_
  rw [Face.route_self,runeAt_watch,
    show l.map (Route.id f).vec = l from List.map_id l]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Parade
