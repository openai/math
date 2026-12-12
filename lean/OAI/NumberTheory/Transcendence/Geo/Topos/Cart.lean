module

public import OAI.NumberTheory.Transcendence.Geo.Topos.FiberSeq
public import OAI.NumberTheory.Transcendence.Geo.Topos.GodExact

/-!
# Cartesian squares under Godement

`CxSh.IsCart.onCochains`, `.rg`, `.god`.

To prove preservation, use the short exact sequences

```
B[-1] --> fiber(t)  --> A
  |            |        | t
B[-1] --> fiber(id) --> B
```

Thus anything that preserves short exact sequences takes the right square
to a homotopy cartesian square. Now suppose it also preserves
quasi-isomorphisms. To see it preserves cartesian squares with first arrow
`t`, note the map of fibers is a quasi-isomorphism; now compare squares
as above and paste.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.CxSh

variable {S : Site} {A : CxSh S} {B : CxSh S} {C : CxSh S} {D : CxSh S}
variable {t : A.Hom B} {l : A.Hom C} {r : B.Hom D} {b : C.Hom D}

lemma IsCart.of_chart (w : r.comp t = b.comp l)
    (s : ∀ U, Cx.IsCart (t.onSection (S.yon U)) (l.onSection (S.yon U))
      (r.onSection (S.yon U)) (b.onSection (S.yon U))) :
    IsCart t l r b :=
  (isCart_iff w).mpr (Hom.qiso_of_chart _ fun U => (fiber.isCart_section_iff w _).mp (s U))

namespace fiber

attribute [local irreducible] Hom.onCochains

lemma isCart_onCochains_toPath (t : A.Hom B) (U : Sh S) :
    Cx.IsCart ((toPath t).onCochains U) ((π t).onCochains U)
      ((π (.id B)).onCochains U) (t.onCochains U) := by
  refine Cx.IsCart.flip ((Cx.ShortExact.isCart_right_iff (.id _) _ _ ?_ ?_
    ((shortExact t).onCochains U) ((shortExact (.id B)).onCochains U)).mpr Cx.Hom.qiso_id)
  · rw [← Hom.onCochains_comp, toPath_ι, Cx.Hom.comp_id]
  · rw [← Hom.onCochains_comp, ← Hom.onCochains_comp, π_toPath]

lemma isCart_onCochains_iff (w : r.comp t = b.comp l) (U : Sh S) :
    Cx.IsCart (t.onCochains U) (l.onCochains U) (r.onCochains U) (b.onCochains U) ↔
      ((map l r w.symm).onCochains U).Qiso := by
  have e : ((pathMap r).onCochains U).comp ((toPath t).onCochains U) =
      ((toPath b).onCochains U).comp ((map l r w.symm).onCochains U) := by
    rw [← Hom.onCochains_comp, ← Hom.onCochains_comp, toPath_map]
  have h := (qiso_pathMap r).onCochains U
  rw [← Cx.isCart_iff_of_cube_cart (isCart_onCochains_toPath t U) _ _
    (isCart_onCochains_toPath b U) e]
  · exact ⟨fun s => s.vert_iff.mpr h, fun g => .of_vert e g h⟩
  · rw [← Hom.onCochains_comp, ← Hom.onCochains_comp, w]
  · rw [← Hom.onCochains_comp, ← Hom.onCochains_comp, π_map]
  · rw [← Hom.onCochains_comp, ← Hom.onCochains_comp, π_pathMap]

end fiber

lemma isCart_onCochains (w : r.comp t = b.comp l) (U : Sh S)
    (s : ∀ p, U p → Cx.IsCart (t.app p) (l.app p) (r.app p) (b.app p)) :
    Cx.IsCart (t.onCochains U) (l.onCochains U) (r.onCochains U) (b.onCochains U) :=
  (fiber.isCart_onCochains_iff w U).mpr
    (Hom.qiso_onCochains _ U fun p x => (s p x).qiso)

lemma IsCart.onCochains (s : IsCart t l r b) (U : Sh S) :
    Cx.IsCart (t.onCochains U) (l.onCochains U) (r.onCochains U) (b.onCochains U) :=
  isCart_onCochains s.comm U fun p _ => s p

lemma IsCart.rg (s : IsCart t l r b) : Cx.IsCart t.rg l.rg r.rg b.rg :=
  s.onCochains _

lemma IsCart.god (s : IsCart t l r b) : IsCart t.god l.god r.god b.god :=
  of_chart (by rw [← Hom.god_comp, ← Hom.god_comp, s.comm]) fun U => s.onCochains (S.yon U)

end OAI.NumberTheory.Transcendence.CxSh
