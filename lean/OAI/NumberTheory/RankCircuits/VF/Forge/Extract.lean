/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Forge.Kindled

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF.Forge

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096


variable {z : Archive} {s : Slot}
variable [PlaceAPI]

variable {p : Pair} {X : Wind z} {Y : Flurries z p}
variable {Z : Core z} {R : Wind z} {T : Flurries z p}

variable {t : Slot} {x y : ℝˢ}

/-- Candidate output by loose cuts (slot) and source cuts (section). -/
def extract (Z : Core z) : Output z where
  Y s := Z.boxMap (z.vf.loose s) (-amplitude) amplitude (z.vf.loose_mono s)
  K x := Z.boxMap (z.vf.source x) (-amplitude) amplitude (z.vf.source_mono x)

@[legal] theorem legal_extract : Legal (extract (z:=z)) := by unfold extract; legal

theorem fine (z : Archive) {s : Slot} (hs : s.Good pin) : s.Good z.vf.f := by xtrop

section
omit [PlaceAPI]

private theorem neg_ampl : -amplitude ∈ dial := dial_mesh.lo ▸ dial.lo_mem
private theorem pos_ampl : amplitude ∈ dial := dial_mesh.hi ▸ dial.hi_mem

end

namespace Kindled
variable (h : Kindled X Z)
include h

theorem onY (s) : ((extract Z).Y s).On dial :=
  h.grid.boxCuts neg_ampl pos_ampl _ (z.vf.loose_mono s)
theorem onK (x) : ((extract Z).K x).On dial :=
  h.grid.boxCuts neg_ampl pos_ampl _ (z.vf.source_mono x)

theorem cutY (hs : s.Good pin) (u) :
    ((extract Z).Y s).cut u = z.vf.loose s (Z.cut u) := by
  rw [extract, Flag.cut_boxMap]
  split
  · rw [h.box.high ‹_›,z.vf.loose_bot s]
  split
  · rw [h.box.low ‹_›,z.vf.loose_top (fine z hs)]
  rfl

theorem cutK (hx : Sized x) (u) :
    ((extract Z).K x).cut u = z.vf.source x (Z.cut u) := by
  rw [extract, Flag.cut_boxMap]
  split
  · rw [h.box.high ‹_›,z.vf.source_bot (by xtrop) (by xtrop)]
  split
  · rw [h.box.low ‹_›,z.vf.source_top]
  rfl

theorem res (hs : s.Good pin) (ht : t.Good pin) (le : t ≤ s) (u) :
    (z.main.res s t).image (((extract Z).Y s).cut u) = ((extract Z).Y t).cut u := by
  have ls : z.main.Live s := by xtrop
  rw [h.cutY hs, h.cutY ht]
  unfold SQ.Setup.loose SQ.Setup.enter
  have c : z.main.Cheap (z.main.powMat z.vf.p₀ (- (z.vf.offset : ℤˢ))) := by xtrop only [z.vf.neg_fare]
  rw [← Hom.image_comp, ← Hom.comp_assoc, z.main.res_ver ls le c,
      Hom.comp_assoc, z.main.res_ev ls le z.vf.exp_width]

theorem vx (hx : Sized x) (hy : Sized y) (c) (m : z.main.Pass x y (z.main.scalar c)) (u) :
    (z.main.vx x y (z.main.scalar c)).image (((extract Z).K x).cut u)
      ⊆ₐ[pin] ((extract Z).K y).cut u := by
  rw [h.cutK hx,h.cutK hy]
  exact (z.vf.source_scalar (h.clean.cut u).fixed m
    (by xtrop only [hx,hy,z.main.price_le m.ok,m.covers])).weaken_eye (by xtrop)

variable [SQ.Tight]

theorem portrait (hs : s.Good pin) :
    z.vf.Portrait s Z ((extract Z).Y s) :=
  ⟨h.clean.fits,⟨_,by xtrop, dial_box (h.onY _)⟩,fun u => by
    rw [h.cutY hs]
    exact SQ.Tight.loose (fine z hs) (h.clean.cut u)⟩

variable [SQ.Soundness]

theorem stable31 (hs : s.Good pin) (u) :
    z.main.Stable s (QS 31000000) (((extract Z).Y s).cut u) :=
  (((h.portrait hs).cut u).paid.stable (fine z hs)).weaken (by xtrop)

theorem ev (hs : s.Good pin) (hx : Sized x) (u) :
    (z.main.ev s x).image (((extract Z).K x).cut u)
      ⊆ₐ[pin] ((extract Z).Y s).cut u := by
  rw [h.cutK hx]
  exact (((h.portrait hs).cut u).ev_source (fine z hs) (h.clean.cut u)
    (by xtrop) (by xtrop)).weaken_eye (by xtrop)

theorem lengthY (hs : s.Good pin) (u) :
    (((extract Z).Y s).cut u).dim / z.main.G.res s.mu
      =ₐ[z.main.G.res pin.v] (Z.cut u).dim / z.main.G.res z.vf.len := by
  have l : 0 < z.vf.len ∧ z.main.G.Mod z.vf.len ∧ z.main.G.Mod z.vf.len⁻¹ := by xtrop only []
  have m : pin.Mod s.mu ∧ pin.Mod s.mu⁻¹ ∧ 0 < s.mu := by xtrop only [hs]
  xrtrop -triggers only [m,l,edge_v (pin_G z),pin_f z,Scale.res_approx l.2.1,
    Scale.res_approx (m.1.mono (pin_G z)),((h.portrait hs).cut u).dim (fine z hs)]

theorem loss_bound (hx : Sized x) (u) :
    |(z.vf.loss x (Z.cut u)).val| ≤ wickRatio * Q 3800 := by
  have v := (h.clean.cut u).fixed
  xrtrop only [SQ.Tight.loss_le (b:=x) v (by xtrop only [hx]) (by xtrop only [hx]),
    SQ.Tight.loss_nonneg (b:=x) v (by xtrop only [hx]) (by xtrop only [hx]), h.debt u]

theorem lengthK (hs : s.Good pin) (hx : Wide x) (u) :
    (((extract Z).K x).cut u).dim / z.main.G.res x
      =ₐ[z.main.G.res gS.v] (((extract Z).Y s).cut u).dim / z.main.G.res s.mu := by
  rw [h.cutK hx.sized]
  trans (Z.cut u).dim / z.main.G.res z.vf.len
  · rw [← sub_sub_cancel (_ * _) ((z.vf.source x _).dim),
      ← z.vf.loss_eq (by xtrop only [hx]), sub_div,
      mul_div_cancel_left₀ _ (by xrtrop only [hx])]
    xrtrop only [hx,h.loss_bound hx.sized u]
  · xrtrop -triggers only [h.lengthY hs u,edge_v (gS_G z),edge_v (pin_G z),gS_brisk,brisk_pin]

end Kindled

end OAI.NumberTheory.RankCircuits.VF.Forge
