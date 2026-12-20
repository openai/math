module

public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Models

/-!
# Reading hot leak via finite window defect
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR Stage Tower
set_option synthInstance.maxSize 4096

namespace Tower.Lat

variable {D : Stage} {M : D.Motion} {X Y : Tower M}

/-- The finite window cut of a lattice presented in an image-plus-lattice form. -/
theorem cut_pass {f : X ⟶ₜ Y} {L K S : X.Lat} {L' K' T P : Y.Lat}
    (h : f.Sends L L') (k : f.Sends K K')
    (s : S ≤ L) (t : T ≤ L')
    (e : P.sg = S.sg.map f.toAdd ⊔ T.sg) :
    P.cut L' K' = (f.win h k).map (S.cut L K) ⊔ T.cut L' K' := by
  apply le_antisymm
  · intro z hz
    obtain ⟨⟨z,hz⟩,b,rfl⟩ := mem_cut.mp hz
    change z ∈ P.sg at b
    rw [e] at b
    obtain ⟨_,⟨x,hx,rfl⟩,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp b
    let u : L.sg := ⟨x,s hx⟩
    refine Stage.Obj.Cut.mem_sup.mpr ⟨_,
      Stage.Obj.Hom.mem_map.mpr ⟨_,mem_cut.mpr ⟨u,hx,rfl⟩,rfl⟩,
      _,mem_cut.mpr ⟨⟨y,t hy⟩,hy,rfl⟩,?_⟩
    rw [f.win_cls, ← map_add]; rfl
  · apply sup_le
    · intro z hz
      obtain ⟨x,gx,rfl⟩ := Stage.Obj.Hom.mem_map.mp hz
      obtain ⟨x,hx,rfl⟩ := mem_cut.mp gx
      rw [f.win_cls]
      refine mem_cut.mpr ⟨_,?_,rfl⟩
      change _ ∈ P.sg
      rw [e]
      exact AddSubgroup.mem_sup_left ⟨_,hx,rfl⟩
    · apply cut_mono
      change T.sg ≤ P.sg
      rw [e]
      exact le_sup_right

end Tower.Lat

namespace RC

open OAI.NumberTheory.RankCircuits NSA Growth HX

variable {G : Scale} {κ : HX.Sig G} {H : HX G κ} [H.Rolls]
variable {B : G.R} {D : Stage} {M : D.Motion}
variable {read : ∀ X : H.Obj, X.Sub → X.Sub → G.R}
  {P : Heat H B read M} {X Y Z : H.Obj} {x y z : Tower M}

namespace Heat.Link
variable {l : P.Link X x} {m : P.Link Y y}
  {R : X.Sub} {r : x.Sub} {S : Y.Sub} {s : y.Sub}

theorem Models.pass {U : X.Sub} {V : Y.Sub} (u : Brief U) (v : Brief V)
    (hr : l.Models R r) (hs : m.Models S s)
    {f : X ⟶ₕ Y} (le : f.image U ≤ V) :
    (m.lat (f.image R ⊔ S ⊔ V)).cut m.base (m.lat V) =
      ((l.map m f).win (l.sends m f) (l.sends_lat m f u v le)).map
        (r.cut l.base (l.lat U)) ⊔ s.cut m.base (m.lat V) := by
  rw [← hr.cut u, ← hs.cut v]
  refine Lat.cut_pass _ _ (l.lat_le_base (u.mono le_sup_right))
    (m.lat_le_base (v.mono le_sup_right)) ?_
  rw [← l.lat_image m f (u.mono le_sup_right) (v.mono le_sup_right), HX.Hom.image_sup,
    sup_assoc, sup_assoc, sup_eq_right.mpr (le.trans le_sup_right)]

/-- Window defect as the leak between the two intermediate lattices. -/
theorem Models.defect (unit : M.unit = 1)
    {L K : x.Lat} {L' K' : y.Lat} {U : X.Sub} {V : Y.Sub}
    (eL : l.base = L) (eL' : m.base = L')
    (eK : l.lat U = K) (eK' : m.lat V = K')
    (u : Brief U) (v : Brief V)
    (hr : l.Models R r) (hs : m.Models S s)
    {T t} (ht : m.Models T t)
    {f : X ⟶ₕ Y} (le : f.image U ≤ V) (pass : f.image R ⊔ S ≤ T)
    (h : (l.map m f).Sends L L') (k : (l.map m f).Sends K K') :
    HasSt (read Y (T ⊔ V) (f.image R ⊔ S ⊔ V))
      (len (t.cut L' K') -
        len (((l.map m f).win h k).map (r.cut L K) ⊔ s.cut L' K')) := by
  subst L L' K K'
  have j := v.mono (show V ≤ T ⊔ V from le_sup_right)
  have w := v.mono (show V ≤ f.image R ⊔ S ⊔ V from le_sup_right)
  rw [← ht.cut v, ← Models.pass u v hr hs le,
    Lat.len_cut_of_le (m.lat_le v le_sup_right) (m.lat_le_base j),
    Lat.len_cut_of_le (m.lat_le v le_sup_right) (m.lat_le_base w),
    unit, one_mul, one_mul, sub_sub_sub_cancel_right,
    ← gap_of_ge (m.lat_le w (sup_le_sup_right pass _))]
  exact m.lat_st j w

end OAI.NumberTheory.ShaFiniteness.RC.Heat.Link
