module

public import OAI.NumberTheory.Langlands.LatticeModifications.Direction
public import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Hom
import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Util
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Comparing financial stages
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Direction

open Lab

variable {σ τ : Type} {L : Lab σ} {M : Lab τ}

/-- A comparison of financial stages respects widths. -/
structure Pass (d : Direction L) (e : Direction M)
    (p : Route σ τ) (f : d.desk.Hom e.desk) : Prop where
  zero : p 0 = 0
  at_zero : f.route 0 = 0
  safe : p.Safe L M
  finance : f.route.Safe d.cone e.cone
  through : f.route.comp d.old = e.old.comp p

variable {d : Direction L} {e : Direction M} {p : Route σ τ}
    {f : d.desk.Hom e.desk}

theorem Cheap.pass {s t r y} (h : d.Cheap s t r y) (g : d.Pass e p f) :
    e.Cheap (f.script s) t r (f.route.vec y) := by
  obtain ⟨pay,free,b,u,v⟩ := h.budget
  refine ⟨f.sound h.sound, h.pos, g.finance.nn h.nn,
    f.depth '' pay, f.route.vec '' free, f.budgetTop b (Set.mapsTo_image ..) (Set.mapsTo_image ..),
    ?_, ?_⟩
  · rintro _ ⟨x,i,rfl⟩
    rw [← map_smul]
    exact g.finance.fits (u x i)
  · rintro _ ⟨x,i,rfl⟩
    rw [f.v,← map_smul]
    exact g.finance.le (v x i)

theorem Cheap.pass_old {s t r y} (h : d.Cheap s t r (d.old.vec y)) (g : d.Pass e p f) :
    e.Cheap (f.script s) t r (e.old.vec (p.vec y)) := by
  change e.Cheap _ _ _ ((e.old.comp p).vec y)
  rw [← g.through]
  exact h.pass g

theorem Eligible.pass {s} (h : d.Eligible s) (g : d.Pass e p f) :
    e.Eligible (f.script s) :=
  let ⟨_,_,_,hy,c⟩ := h
  (c.pass_old g).eligible (g.safe.nn hy)

theorem Pass.refl (d : Direction L) :
    d.Pass d (.id σ) (.id d.desk) :=
  ⟨rfl, rfl, (Route.enters_id _).toSafe, (Route.enters_id _).toSafe, rfl⟩

theorem Pass.comp {ν} {N : Lab ν} {b : Direction N}
    {q : Route τ ν} {u : e.desk.Hom b.desk}
    (h : e.Pass b q u) (k : d.Pass e p f) :
    d.Pass b (q.comp p) (u.comp f) := by
  refine ⟨?_, ?_, h.safe.comp k.safe, h.finance.comp k.finance, ?_⟩
  · change q (p 0) = _
    rw [k.zero,h.zero]
  · change u.route (f.route 0) = _
    rw [k.at_zero,h.at_zero]
  · rw [← Route.comp_assoc,← h.through,Route.comp_assoc,← k.through]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Direction
