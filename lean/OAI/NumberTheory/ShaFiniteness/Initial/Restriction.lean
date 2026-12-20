module
public import OAI.NumberTheory.ShaFiniteness.Initial.Fits
public import OAI.NumberTheory.ShaFiniteness.Initial.Warm
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Hot
public import OAI.NumberTheory.RankCircuits.Square.STA.Restrict

/-!
# Real slot restrictions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX Filter OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096
open Play (lip)

theorem lip_mono : ∀ {s t}, s ≤ t → lip s ≤ lip t := by
  intro s t h; standardize; exact h

namespace World
variable (u : World) {s t : Stamp}

def res (s t) : (u.tile s).obj ⟶ₒ (u.tile t).obj :=
  (u.tile s).cold.map (u.tile t).cold (u.z.res (lip s) (lip t))

def rhot (s t v) : (u.tile s).loc v ⟶ₜ (u.tile t).loc v :=
  ((u.tile s).hot v).map ((u.tile t).hot v) (u.z.resY (lip s) (lip t) (std v.1) .canon)

theorem res_surj (h : t ≤ s) : Function.Surjective (u.res s t) :=
  (u.tile s).cold.surjective (u.tile t).cold (u.z.res_surj (u.lip_live s) (lip_mono h))

theorem res_act (h : t ≤ s) {T : u.d.Bop} (k : T.Rat) :
    (u.res s t).comp ((u.tile s).act T) = ((u.tile t).act T).comp (u.res s t) := by
  change (u.res s t).comp ((u.tile s).cold.map _ (u.playX _ T)) =
    ((u.tile t).cold.map (u.tile t).cold (u.playX _ T)).comp _
  rw [res, ← RC.Cold.Link.map_comp, ← RC.Cold.Link.map_comp,
      u.playX_res (u.lip_live s) (lip_mono h) k]

theorem spec (h : t ≤ s) (w w' v) :
    ((u.tile s).can w).Spec ((u.tile t).can w') (u.res s t) v (u.rhot s t v) :=
  ((u.tile s).link w).spec ((u.tile t).link w') v
    (u.z.slot_spec_res (M := .canon) (u.lip_live s) (lip_mono h) (u.has v.1) _ _ u.z.valid_canon)

theorem spec_sep (h : t ≤ s) (w w' v) :
    ((u.tile s).sep w).Spec ((u.tile t).sep w') (u.res s t) v (u.rhot s t v) := by
  have hs : ((u.tile s).sep w).Spec ((u.tile t).sep w') (u.res s t) v _ :=
    ((u.tile s).sepLink w).spec ((u.tile t).sepLink w') v
      (u.z.slot_spec_res (M := .sep) (u.lip_live s) (lip_mono h) (u.has v.1) _ _ u.z.valid_sep)
  have g : ((u.tile s).sep w).Sync ((u.tile t).sep w') (u.res s t) v (u.rhot s t v) :=
    (u.spec h w w' v).sync
  rwa [g.unique hs.sync]

theorem onto (h : t ≤ s) (v) :
    (u.rhot s t v).Onto ((u.tile s).base v) ((u.tile t).base v) := by
  have eq := (u.z.resY_surj_canon (u.lip_live s) (lip_mono h) (u.has v.1)).range
  have k := (((u.tile s).link 0).hot v).onto_base (((u.tile t).link 0).hot v)
    (u.z.resY (lip s) (lip t) (std v.1) .canon) (eq.symm ▸ RC.brief_top)
  erw [eq,← RC.Heat.Link.base,
    ((u.tile s).link 0).base, ((u.tile t).link 0).base] at k
  exact k

theorem res_fee (h : t ≤ s) (w) :
    ((u.tile s).sep w).Fee ((u.tile t).sep w) (u.res s t) (ceiling u.κ t) := by
  have b := u.z.slot_res (u.lip_live s) (lip_mono h) (x := std w) (by trop) u.z.worn_sep
  exact ((u.tile s).sepLink w).fee ((u.tile t).sepLink w) _ (by rtrop only [b.pole, u.tax_le t])

end OAI.NumberTheory.ShaFiniteness.Init.World
