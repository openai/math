module

public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.PanelMask
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.HotBasic

/-!
# Masking a thermal realization
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.RC
open OAI.NumberTheory.RankCircuits NSA Growth HX
open OAI.NumberTheory.HeckeWeil.AR Stage Tower
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {H : HX G κ} [H.Rolls]
variable {B : G.R} {D : Stage} {M : D.Motion}

namespace Heat

variable {I : Type} (P : Panels H I) (i : I)
variable {d : G.R}

def mask (Q : Heat H B (fun _ U V => d * U.leak V) M) (b : 0 < B) :
    Heat H B (fun _ U V =>
      d * ((P.proj i _).image U).leak ((P.proj i _).image V)) M where
  loc _ h := Q.loc _ (P.bar_mask i b h)
  lat h U := Q.lat (P.bar_mask i b h) (P.shade i U)
  map h k f := Q.map (P.bar_mask i b h) (P.bar_mask i b k) (P.map i f)
  map_id h := by rw [P.map_id,Q.map_id]
  map_add _ _ _ _ := by rw [P.map_add,Q.map_add]
  map_comp _ k _ _ _ := by rw [P.map_comp,Q.map_comp _ (P.bar_mask i b k)]
  inf _ _ _ h k := by rw [P.shade_inf,Q.inf _ (P.brief_shade i h) (P.brief_shade i k)]
  sup _ _ _ h k := by rw [P.shade_sup,Q.sup _ (P.brief_shade i h) (P.brief_shade i k)]
  roll _ _ _ h hd := by rw [P.shade_roll,Q.roll _ _ (P.brief_shade i h) hd]
  preimage _ _ _ _ h _ := by
    rw [P.shade_preimage,P.shade_top]
    exact Q.preimage _ _ _ (P.brief_shade i h) _
  image _ _ _ _ _ h k := by
    rw [P.shade_sup,P.shade_image]
    exact Q.image _ _ _ (P.brief_shade i h) (P.brief_shade i k)
  measure _ _ _ h k := by
    rw [← P.leak_shade]
    exact Q.measure _ (P.brief_shade i h) (P.brief_shade i k)

theorem mask_proj (Q : Heat H B (fun _ U V => d * U.leak V) M) (b : 0 < B)
    {X : H.Obj} {x : Tower M} (l : (Q.mask P i b).Link X x) :
    l.map l (P.proj i X) = x.id := by
  have e : (Q.mask P i b).map l.bar l.bar (P.proj i X) =
      (Q.mask P i b).map l.bar l.bar (HX.Hom.id X) := by
    dsimp [mask]
    rw [P.map_proj,P.map_id]
  rw [← l.map_id]
  unfold Link.map
  rw [e]

end OAI.NumberTheory.ShaFiniteness.RC.Heat
