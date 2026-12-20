module

public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Heat

/-! Operations via hot links. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.RC
open OAI.NumberTheory.RankCircuits NSA Growth HX
open OAI.NumberTheory.HeckeWeil.AR Stage Tower
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {H : HX G κ} [H.Rolls]
variable {B : G.R} {D : Stage} {M : D.Motion}

namespace Heat
variable {read : ∀ X : H.Obj, X.Sub → X.Sub → G.R}
  {P : Heat H B read M}
  {X Y Z : H.Obj} {x y z : Tower M}

namespace Link
variable (l : P.Link X x) (m : P.Link Y y) (n : P.Link Z z)
    {U V : X.Sub}

theorem mem_lat (U) (u : x) :
    u ∈ l.lat U ↔ l.iso.symm u ∈ P.lat l.bar U := Iff.rfl

theorem iso_mem (U) (u) :
    l.iso u ∈ l.lat U ↔ u ∈ P.lat l.bar U := by
  rw [mem_lat,l.iso.symm_apply_apply]

theorem map_apply (f : X ⟶ₕ Y) (u : x) :
    l.map m f u = m.iso (P.map l.bar m.bar f (l.iso.symm u)) := rfl

theorem map_iso (f : X ⟶ₕ Y) (u) :
    l.map m f (l.iso u) = m.iso (P.map l.bar m.bar f u) := by
  rw [map_apply,l.iso.symm_apply_apply]

@[simp] theorem lat_top : l.lat ⊤ = l.base := rfl

@[simp] theorem map_id : l.map l (HX.Hom.id _) = x.id := by
  ext
  simp [map_apply,Heat.map_id]

theorem map_comp (g : Y ⟶ₕ Z) (f : X ⟶ₕ Y) :
    l.map n (g.comp f) = (m.map n g).comp (l.map m f) := by
  ext
  simp [map_apply,P.map_comp _ m.bar _ g f]


theorem map_add (f g : X ⟶ₕ Y) :
    l.map m (f+g) = l.map m f + l.map m g := by
  ext
  simp [map_apply, P.map_add]

@[simp] theorem map_zero : l.map m 0 = 0 := by
  simpa using (l.map_add m 0 0).symm

theorem map_sub (f g : X ⟶ₕ Y) :
    l.map m (f-g) = l.map m f - l.map m g := by
  rw [eq_sub_iff_add_eq, ← map_add, sub_add_cancel]

theorem lat_inf (h : Brief U) (k : Brief V) :
    l.lat (U ⊓ V) = l.lat U ⊓ l.lat V := by
  rw [lat, P.inf _ h k]
  ext; rfl

theorem lat_sup (h : Brief U) (k : Brief V) :
    l.lat (U ⊔ V) = l.lat U ⊔ l.lat V := by
  rw [lat,P.sup _ h k]
  apply le_antisymm _ (sup_le (l.iso.lat_mono le_sup_left) (l.iso.lat_mono le_sup_right))
  apply l.iso.lat_le.mpr
  intro u hu
  obtain ⟨a,ha,b,hb,rfl⟩ := Tower.Lat.mem_sup.mp hu
  rw [_root_.map_add]
  exact Tower.Lat.mem_sup.mpr ⟨_,(l.iso_mem ..).mpr ha,_,(l.iso_mem ..).mpr hb,rfl⟩

theorem lat_le (h : Brief U) (k : U ≤ V) : l.lat U ≤ l.lat V := by
  rw [← inf_eq_left,← l.lat_inf h (h.mono k),inf_eq_left.mpr k]

theorem lat_le_base (h : Brief U) : l.lat U ≤ l.base := l.lat_le h le_top


theorem lat_st (h : Brief U) (k : Brief V) :
    HasSt (read X U V) (gap (l.lat U) (l.lat V)) := by
  rw [gap, ← l.lat_inf h k, ← Lat.idx_eq, lat, lat, l.iso.idx_lat, Lat.idx_eq,
    P.inf _ h k]
  exact P.measure l.bar h k

theorem lat_down (h : Brief U) {d : ℝ} (hd : 0 ≤ d) :
    l.lat (U.roll (G.ofReal d)) = (l.lat U).down d := by
  rw [lat, P.roll _ _ h hd, l.iso.lat_down]; rfl

theorem base_down {d : ℝ} (hd : 0 ≤ d) :
    l.lat (X.rollIm (G.ofReal d)) = l.base.down d :=
  l.lat_down brief_top hd

theorem mem_preimage (f : X ⟶ₕ Y) {W : Y.Sub} (h : Brief W) (u) :
    u ∈ l.lat (f.preimage W) ↔ u ∈ l.base ∧ l.map m f u ∈ m.lat W := by
  rw [mem_lat, P.preimage _ m.bar f h, map_apply, iso_mem]; rfl

theorem sends (f : X ⟶ₕ Y) : (l.map m f).Sends l.base m.base := by
  intro u hu
  have e : f.preimage ⊤ = ⊤ := by ext; simp
  exact ((l.mem_preimage m f brief_top u).mp (e.symm ▸ hu)).2

theorem sends_lat (f : X ⟶ₕ Y) {W : Y.Sub} (h : Brief U) (k : Brief W)
    (e : f.image U ≤ W) :
    (l.map m f).Sends (l.lat U) (m.lat W) := fun _ hu =>
  ((l.mem_preimage m f k _).mp (l.lat_le h (HX.Hom.image_le.mp e) hu)).2


theorem lat_image (f : X ⟶ₕ Y) {W : Y.Sub} (h : Brief U) (k : Brief W) :
    (m.lat (f.image U ⊔ W)).sg =
      (l.lat U).sg.map (l.map m f).toAdd ⊔ (m.lat W).sg := by
  apply le_antisymm
  · intro v
    obtain ⟨v,rfl⟩ := m.iso.bijective.2 v
    intro hv
    have hv' := (m.iso_mem ..).mp hv
    rw [← Lat.mem_sg,P.image l.bar _ f h k] at hv'
    obtain ⟨_,⟨u,hu,rfl⟩,w,hw,rfl⟩ := AddSubgroup.mem_sup.mp hv'
    exact AddSubgroup.mem_sup.mpr ⟨_,⟨l.iso u,(l.iso_mem ..).mpr hu,l.map_iso m f u⟩,
      _,(m.iso_mem ..).mpr hw, (_root_.map_add _ _ _).symm⟩
  · exact sup_le (AddSubgroup.map_le_iff_le_comap.mpr <|
      l.sends_lat m f h (k.mono le_sup_right) le_sup_left) (m.lat_le k le_sup_right)


open Filter Topology

private theorem lat_down' (h : Brief U) (r : ℝ) :
    l.lat (U.roll (G.ofReal r)) = (l.lat U).down (max r 0) := by
  rcases le_total 0 r with k|k
  · rw [l.lat_down h k,max_eq_left k]
  · have hk : G.ofReal r ≤ 0 := by shadow_part G.R at k; exact k
    rw [U.roll_nonpos hk,max_eq_right k, Lat.down_zero]

theorem lat_roll [D.Strict] (h : Brief U) {d : G.R} {r : ℝ}
    (k : HasSt d r) (hr : 0 ≤ r) :
    l.lat (U.roll d) = (l.lat U).down r := by
  rw [← l.lat_down h hr]
  have lo (s : ℝ) (hs : s < r) :
      len (l.lat (U.roll d)) ≤ len (l.lat U) - x.rank * (max s 0) := by
    have q : G.ofReal s ≤ d := by shadow_part G.R [k] at hs; trop
    rw [← Lat.len_down,← l.lat_down' h]
    exact len_mono (l.lat_le (h.roll k.bdd) (U.roll_anti q))
  have hi (s : ℝ) (hs : r < s) :
      len (l.lat U) - x.rank * (max s 0) ≤ len (l.lat (U.roll d)) := by
    have q : d ≤ G.ofReal s := by shadow_part G.R [k] at hs; trop
    rw [← Lat.len_down,← l.lat_down' h]
    exact len_mono (l.lat_le (h.roll (HasSt.ofReal G s).bdd) (U.roll_anti q))


  have e : len (l.lat (U.roll d)) = len (l.lat (U.roll (G.ofReal r))) := by
    rw [l.lat_down' h, Lat.len_down]
    have c : Continuous (fun s : ℝ => len (l.lat U) - x.rank * (max s 0)) :=
      continuous_const.sub (continuous_const.mul (continuous_id.max continuous_const))
    exact le_antisymm
      (ge_of_tendsto (c.continuousWithinAt (s:=Set.Iio r) (x:=r))
        (eventually_nhdsWithin_of_forall lo))
      (le_of_tendsto (c.continuousWithinAt (s:=Set.Ioi r) (x:=r))
        (eventually_nhdsWithin_of_forall hi))
  rcases le_total d (G.ofReal r) with hd|hd
  · exact (eq_of_len_eq (l.lat_le (h.roll (HasSt.ofReal G r).bdd) (U.roll_anti hd)) e.symm).symm
  · exact eq_of_len_eq (l.lat_le (h.roll k.bdd) (U.roll_anti hd)) e

theorem lat_rollIm [D.Strict] {d : G.R} {r : ℝ}
    (k : HasSt d r) (hr : 0 ≤ r) :
    l.lat (X.rollIm d) = l.base.down r :=
  l.lat_roll brief_top k hr

end OAI.NumberTheory.ShaFiniteness.RC.Heat.Link
