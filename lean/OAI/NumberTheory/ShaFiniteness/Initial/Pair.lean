module
public import OAI.NumberTheory.ShaFiniteness.Initial.Radial
public import OAI.NumberTheory.ShaFiniteness.Initial.Restriction

/-!
# Lifting a pair of hot restrictions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX Filter OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096
open Play (lip)

namespace World
variable (u : World) {s l r : Stamp}

private def radius (s v) (c : ℝˢ) : (u.tile s).loc v ⟶ₜ (u.tile s).loc v :=
  ((u.tile s).hot v).map ((u.tile s).hot v) (u.z.radY (lip s) (std v.1) .canon c)

private theorem sends_radius (s v c) :
    (u.radius s v c).Sends ((u.tile s).base v) ((u.tile s).base v) := by
  have k : ((u.tile s).hot v).base = (u.tile s).base v := ((u.tile s).link 0).base v
  rw [← k]
  exact ((u.tile s).hot v).sends ((u.tile s).hot v) _

private theorem through (h : l ≤ s) (v c x) :
    u.rhot s l v (u.radius s v c x) = u.radius l v c (u.rhot s l v x) := by
  rw [← Tower.Hom.comp_apply, ← Tower.Hom.comp_apply]
  unfold radius rhot
  rw [← RC.Heat.Link.map_comp, ← RC.Heat.Link.map_comp,
      u.z.resY_radY (u.lip_live s) (lip_mono h) (u.has v.1) u.z.valid_canon c]

theorem rhot_pair (h : Stamp.Bifurcates s l r) (v) :
    ∀ y ∈ (u.tile l).base v, ∀ z ∈ (u.tile r).base v,
      ∃ x ∈ (u.tile s).base v, u.rhot s l v x = y ∧ u.rhot s r v x = z := by
  let c := (lip l).b
  have mid : c = (lip r).a := by simp [c,h.mid]
  have left : u.radius l v c = ((u.tile l).loc v).id := by
    rw [radius, (u.z.radY_on (u.lip_live l) (u.has v.1) u.z.valid_canon).of_ge (by exact le_rfl),
      RC.Heat.Link.map_id]
  have right : u.radius r v c = 0 := by
    rw [radius, (u.z.radY_on (u.lip_live r) (u.has v.1) u.z.valid_canon).of_le mid.le,
      RC.Heat.Link.map_zero]
  intro y hy z hz
  obtain ⟨a,ha,rfl⟩ := (u.onto h.upper v).lift z hz
  obtain ⟨b,hb,eb⟩ := (u.onto h.lower v).lift _
    (((u.tile l).base v).sg.sub_mem hy ((u.onto h.lower v).sends ha))
  refine ⟨_, ((u.tile s).base v).sg.add_mem (u.sends_radius s v c hb) ha, ?_, ?_⟩
  · rw [map_add,u.through h.lower,left,Tower.id_apply,eb,sub_add_cancel]
  · rw [map_add,u.through h.upper,right,Tower.Hom.zero_apply,zero_add]

end OAI.NumberTheory.ShaFiniteness.Init.World
