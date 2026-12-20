module

public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Models
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.HotProd
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Graph

/-! Graphs in the hot limit -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.RC
open OAI.NumberTheory.RankCircuits NSA Growth HX
open OAI.NumberTheory.HeckeWeil.AR Stage Tower
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {H : HX G κ} [H.Rolls]
variable {B : G.R} {D : Stage} {M : D.Motion}
variable {read : ∀ X : H.Obj, X.Sub → X.Sub → G.R}
  {P : Heat H B read M} {X Y Z : H.Obj} {x y z : Tower M}

namespace Heat.Link

variable {l : P.Link X x} {m : P.Link Y y}

theorem Models.graph {f : X ⟶ₕ Y} {r} (h : (l.prod m).Models f.graph r) :
    r = (l.map m f).graph := by
  apply le_antisymm
  · have g : (f.comp (HX.Hom.fst ..) - HX.Hom.snd X Y).image f.graph ≤ ⊥ := by
      rw [HX.Hom.image_le]
      intro _ _ e; simpa [sub_eq_zero] using e
    have k := h.carries m.models_bot g
    rw [map_sub,(l.prod m).map_comp l m, map_fst,map_snd] at k
    intro z hz
    exact (Tower.Hom.mem_graph _).mpr (sub_eq_zero.mp (Sub.mem_bot.mp (k hz)))
  · have g : ((HX.Hom.id X).pair f).image ⊤ ≤ f.graph := by
      intro _ _ e
      obtain ⟨_,_,rfl⟩ := HX.Hom.mem_image.mp e
      simp
    have k := Models.carries l.models_top h g
    rw [map_pair, map_id] at k
    rintro ⟨u,v⟩ e
    obtain rfl : l.map m f u = v := (Tower.Hom.mem_graph _).mp e
    exact k trivial

end OAI.NumberTheory.ShaFiniteness.RC.Heat.Link
