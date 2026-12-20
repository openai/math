/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Ranges
public import OAI.NumberTheory.RankCircuits.VF.Forge.Hazy
public import OAI.NumberTheory.RankCircuits.SQ.Net

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF.Forge

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096


/-- Symmetry precision. -/
@[trop_unfold] abbrev gust := QS 35000000

theorem pin_gust : pin < gust := by trop
theorem gS_pin : gS < pin := by trop
theorem mist_gust : mist < gust := by trop

theorem mist_cap : mist.Mod amplitude := by trop
theorem gS_cap : gS.Mod amplitude := mist_cap.mono mist_gS.le
theorem gust_cap : gust.Mod amplitude := mist_cap.mono mist_gust.le

section speeds
variable (z : Archive)

theorem mist_G : mist ≤ z.main.G := mist_gS.le.trans (gS_G z)
theorem gust_G : gust ≤ z.main.G := by trop
theorem main_cap : z.main.G.Mod amplitude := mist_cap.mono (mist_G z)

variable [PlaceAPI]

theorem gust_g : gust < z.vf.g := by trop
theorem gust_f : gust < z.vf.f := by trop

theorem cap_live : z.vf.Live amplitude := by trop

/-- The fine sweep mesh, as opposed to the output dial. -/
abbrev wheel := z.vf.mesh amplitude (main_cap z)

end speeds

section mesh
variable [PlaceAPI] {z : Archive} {κ : HX.Sig z.main.G} {C : HX z.main.G κ} {V : C.Obj} {X : V.Flag}

theorem wheel_box (h : X.On (wheel z)) : X.box amplitude := by
  have k := h.within
  rw [(z.vf.mesh_spec (cap_live z)).lo,(z.vf.mesh_spec (cap_live z)).hi] at k
  exact k

theorem box_wheel (h : X.box amplitude) :
    X.Within (wheel z).lo (wheel z).hi := by
  rw [(z.vf.mesh_spec (cap_live z)).lo,(z.vf.mesh_spec (cap_live z)).hi]
  exact h

theorem wheel_hazy (h : X.box amplitude) (p : (wheel z).Pick) :
    X.Hazy gust (X.round p) :=
  Flag.Hazy.round (box_wheel h) p (z.vf.mesh_spec (cap_live z)).fine
    ((z.vf.pitch_spec (cap_live z)).2.1.mono (gust_g z).le) (gust_G z)

end mesh

section dial
variable {κ : HX.Sig Camp.main.G} {C : HX Camp.main.G κ} {V : C.Obj} {X : V.Flag}

theorem box_dial (h : X.box amplitude) : X.Within dial.lo dial.hi := by
  rw [dial_mesh.lo,dial_mesh.hi]
  exact h

theorem dial_hazy (h : X.box amplitude) (p : dial.Pick) :
    X.Hazy mist (X.round p) :=
  Flag.Hazy.round (box_dial h) p dial_mesh.fine (by trop) (by trop)

end dial

end OAI.NumberTheory.RankCircuits.VF.Forge
