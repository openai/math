module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kinematics
public import OAI.NumberTheory.Langlands.LatticeModifications.Box
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic

/-!
Reading a recut through a string box.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Site

open MGL

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {q : l.Quake} {s : Bool}
  {x y : q.Site s} {depth : (q.shape.profile s).BoxIdx → ℝ}

lemma plate_near_box (hb : Tags.String.Box (Fr.ideal p) depth x.string y.string)
    (h0 : 0 < depth (.inl 0)) :
    x.plate.Near y.plate
      (depth ∘ (q.shape.profile s).outIdx ∘ (q.shape.arr s).panelEquiv.symm) := by
  have hx : q.Presents x.plate x.string := q.presents_plate ..
  have hy : q.Presents y.plate y.string := q.presents_plate ..
  refine ⟨fun i => ⟨1, ?_⟩, ?_, fun _ => ⟨_,h0,?_⟩⟩
  · simp [hx.z, hy.z]
  · intro i
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    cases i with
    | inl i =>
      rw [Plate.post, Plate.post, Plate.lat, Plate.lat, hx.vertex, hy.vertex]
      exact hb.lat _
    | inr i =>
      erw [Plate.post, Plate.post, Plate.ap, Plate.ap, hx.aux, hy.aux]
      exact hb.aux _
  · rw [Plate.lat, Plate.lat, hx.vertex, hy.vertex]
    exact hb.lat _

lemma see_box [HaveKinematics]
    (hb : Tags.String.Box (Fr.ideal p) depth x.string y.string)
    (h0 : 0 < depth (.inl 0))
    {g} (he : x.label = (y.offset g).label)
    {d : S.Dial} (hd : d.Sorted p q.shape s) {t j : ℝ} (ht : 0 < t)
    (hw : ∀ i, t * Real.exp j * S.clock.speed d.color ((q.shape.arr s).panelEquiv i) ≤
      depth ((q.shape.profile s).outIdx i)) (b) :
    (x.path d b j).See (y.path d b j) (S.move b g) t := by
  have h : (x.path d b j).See ((y.offset g).path d b j) 1 t := by
    refine l.kinematics.near x.realized (y.offset g).realized
      ((x.toAuto_base.trans he).trans (y.offset g).toAuto_base.symm)
      hd ht (plate_near_box hb h0) ?_ b
    intro i
    simpa only [Function.comp_apply, Equiv.apply_symm_apply]
      using hw ((q.shape.arr s).panelEquiv.symm i)
  simpa using h.trans (l.kinematics.offset y g d b j t).symm

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Site
