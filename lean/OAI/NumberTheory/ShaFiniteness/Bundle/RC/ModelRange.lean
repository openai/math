module

public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Models
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Reflect
public import OAI.NumberTheory.RankCircuits.HX.BarExact

/-!
# Modeling free subobjects
-/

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

variable (l : P.Link X x) (m : P.Link Y y)
variable {f : X ⟶ₕ Y}

theorem reflects (h : f.Injective) :
    (l.map m f).Reflects l.base m.base := by
  obtain ⟨a,u,-⟩ := l.bar
  obtain ⟨b,v,-⟩ := m.bar
  have g : f.range.Free B a := by
    rw [← f.image_top]
    exact (HX.Obj.Sub.free_image_iff h).mpr u
  apply (l.sends m f).reflects
  intro d hd z hz k
  rw [← m.base_down hd] at k
  have eq : f.preimage (Y.rollIm (G.ofReal d)) = X.rollIm (G.ofReal d) := by
    apply (show Function.LeftInverse f.preimage f.image from h.preimage_image).injective
    rw [f.image_preimage, f.image_rollIm, g.inf_rollIm v]
  rw [← l.base_down hd, ← eq, l.mem_preimage m f (brief_rollIm Y (HasSt.ofReal G d).bdd)]
  exact ⟨hz,k⟩

theorem models_range (h : f.Injective) :
    m.Models f.range (l.reflects m h).range := by
  intro U V hu hv
  rw [← f.image_preimage, l.lat_image m f (hu.preimage f) hv]
  congr 1
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z,rfl⟩, ((l.mem_preimage m f hu z).mp hz).2⟩
  · rintro ⟨⟨z,rfl⟩,k⟩
    exact ⟨z, (l.mem_preimage m f hu z).mpr
      ⟨(l.reflects m h z).mp (m.lat_le_base hu k),k⟩,rfl⟩

theorem exists_models (R : X.Sub) (k : Bar B R.obj) : ∃ r, l.Models R r := by
  rw [← R.inc_range]
  exact ⟨_, fun {_ _} h k' => (P.root _ k).models_range l R.inc_injective h k'⟩

end OAI.NumberTheory.ShaFiniteness.RC.Heat.Link
