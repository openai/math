/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Book.Slope

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck}
@[trop_unfold] def Pane (k : Setup z) (x : ℝˢ) := 0 ≤ x ∧ x ≤ k.len
@[trop_unfold] def Short (k : Setup z) (x : ℝˢ) := 0 ≤ x ∧ x ≤ 2*k.W.v
@[trop_unfold] def Duo (k : Setup z) (a x : ℝˢ) := 0 ≤ a ∧ 0 ≤ x ∧ a + x ≤ k.len

variable {a x : ℝˢ}

section
theorem Duo.left (h : k.Duo a x) : k.Pane a := by xtrop only [h]
theorem Duo.right (h : k.Duo a x) : k.Pane x := by xtrop only [h]
theorem Duo.total (h : k.Duo a x) : k.Pane (a+x) := by xtrop only [h]
theorem Short.pane (h : k.Short x) : k.Pane x := by xtrop only [h]
theorem Pane.width (h : k.Pane x) : z.Width x := by xtrop only [h]
theorem pane_zero (k : Setup z) : k.Pane 0 := by xtrop only []
theorem short_W (k : Setup z) : k.Short k.W.v := by xtrop only []

end

variable (k)

/-- The window from 0 to x. -/
def ledge (x : ℝˢ) : k.space.Sub := (z.ev k.B x).range

@[legal] theorem legal_ledge : Legal k.ledge := by unfold ledge; legal

variable {k}

theorem Pane.inj (h : k.Pane x) : (z.ev k.B x).Injective :=
  z.ev_inj k.live_B h.width (by change x ≤ₐ[z.G.v] k.len; xtrop only [h])

theorem Pane.dim (h : k.Pane x) : (k.ledge x).dim = z.G.res x := by
  rw [ledge, ← Hom.image_top, h.inj.dim_image, Sub.dim_top,z.dim_V h.width]

theorem ledge_zero (k : Setup z) : k.ledge 0 = ⊥ := by
  rw [← Sub.dim_eq_zero,k.pane_zero.dim,Scale.res_zero]

theorem Pane.section (h : k.Pane x) (Z) : (k.ledge x ⊓ Z).dim = (k.source x Z).dim := by
  rw [ledge,← Hom.image_preimage,h.inj.dim_image]; rfl

namespace Pane

variable (h : k.Pane a)
include h

abbrev exp (_h : k.Pane a) := z.step k.p₀ a
abbrev cmd := z.powMat k.p₀ h.exp

theorem fare : z.fare k.p₀ h.exp =ₐ[z.sharp.v] a :=
  z.step_sharp k.has₀ h.1

theorem ready : z.ReadyVer k.J h.cmd := by
  refine ⟨z.ok_powMat .., ?_⟩
  unfold cmd
  xtrop only [h,h.fare]

def spin : k.space.Aut :=
  ⟨z.ver k.B h.cmd,(z.action k.live_B).pow_bijective (by
    change z.Cheap h.cmd
    xtrop only [h.ready.mod])⟩

theorem spin_fixed {Z} (f : k.Fixed Z) : k.J.Tiny ((h.spin.image Z).delta Z) := by
  have t : h.spin.image Z ⊆ₐ[k.J] Z := f.pow (by xtrop only [h,h.fare])
  xrtrop only [t.tiny,h.spin.dim_image Z,delta_formula (h.spin.image Z) Z]

theorem spin_d (Z) : k.sky.d (h.spin.image Z) =ₐ[k.J.v] k.sky.d Z := by
  xrtrop only [k.sky_d (h.spin.image Z),k.sky_d Z,k.d_global_ver h.ready.mod (u := h.spin) rfl Z]

end Pane

namespace Duo

variable (h : k.Duo a x)

abbrev wall := h.left.spin.image (k.ledge x)

theorem wall_dim : h.wall.dim = z.G.res x := by rw [wall,Iso.dim_image,h.right.dim]

theorem cover : k.ledge (a+x) ≤ k.ledge a ⊔ h.wall := by
  let f := z.vx a (a+x) 1
  let g := z.vx x (a+x) h.left.cmd
  have onto : (f.copair g).Surjective := by
    unfold f g Pane.cmd
    rw [z.powMat_ofNat]
    refine (z.vx_radix h.left.width h.right.width h.total.width ?_ (by trop) ?_).2
    · generalize k.p₀ = p
      standardize
      exact pow_pos p.property.pos _
    · rw [z.logSize_power]; exact h.left.fare
  let e := z.ev k.B (a+x)
  have ef : e.comp f = z.ev k.B a := by
    rw [z.ev_vx k.live_B (h.left.width.pass h.total.width (by xtrop only [h])),
        z.ver_one k.live_B, Hom.id_comp]
  have eg : e.comp g = h.left.spin.hom.comp (z.ev k.B x) :=
    z.ev_vx k.live_B (show z.Pass x (a+x) h.left.cmd from
      ⟨h.right.width,h.total.width,h.left.ready.ok,by
        unfold Pane.cmd; xtrop only [h.left.fare]⟩)
  rw [Sub.le_iff]
  intro v hv
  obtain ⟨t,rfl⟩ := Hom.mem_range.mp hv
  obtain ⟨u,rfl⟩ := onto t
  rw [Hom.copair_apply, Hom.apply_add, ← Hom.comp_apply, ← Hom.comp_apply, ef, eg, Hom.comp_apply]
  exact Sub.mem_sup.mpr ⟨_,Hom.mem_range.mpr ⟨_,rfl⟩,_,Hom.mem_image.mpr
    ⟨_,Hom.mem_range.mpr ⟨_,rfl⟩,rfl⟩,rfl⟩

include h in
theorem add_dim : (k.ledge (a+x)).dim = (k.ledge a).dim + (k.ledge x).dim := by
  rw [h.total.dim,h.left.dim,h.right.dim]
  exact Scale.res_add (by xtrop only [h]) (by xtrop only [h])

theorem slice : k.ledge (a+x) = k.ledge a ⊔ h.wall := by
  refine Sub.eq_of_le_of_dim_ge h.cover ?_
  xrtrop only [h.add_dim,h.wall_dim,h.right.dim,Sub.dim_inf_add_sup (k.ledge a) h.wall]

theorem apart : h.wall ⊓ k.ledge a = ⊥ := by
  rw [inf_comm,← Sub.dim_eq_zero]
  have e := Sub.dim_inf_add_sup (k.ledge a) h.wall
  rw [← h.slice] at e
  cash only [e,h.add_dim,h.wall_dim,h.right.dim]

/-- Embedding in the second window. -/
abbrev lay : z.V x ⟶ₕ k.space := h.left.spin.hom.comp (z.ev k.B x)

theorem lay_top : h.lay.image ⊤ = h.wall := by rw [lay,Hom.image_comp,Hom.image_top]; rfl

theorem lay_le (U) : h.lay.image U ≤ h.wall :=
  (h.lay.image_mono le_top).trans h.lay_top.le

theorem lay_inj : h.lay.Injective := h.left.spin.injective.comp h.right.inj

theorem lay_source (Z) : h.lay.image (k.source x Z) ≤ h.left.spin.image Z := by
  rw [lay,Hom.image_comp]
  exact Hom.image_mono _ (Hom.image_le.mpr le_rfl)

theorem lay_stop (U) {P} (sub : P ≤ k.ledge a) : h.lay.stop U P = ⊥ := by
  rw [← Sub.dim_eq_zero,← h.lay_inj.dim_image, Sub.dim_eq_zero]
  exact bot_unique ((le_inf (h.lay_le _) ((h.lay.image_stop U P).trans sub)).trans h.apart.le)

theorem lay_bound (U) {P} (sub : P ≤ k.ledge a) :
    h.lay.pass U P ≤ k.ledge (a+x) := by
  rw [h.slice,sup_comm]; exact sup_le_sup (h.lay_le _) sub

theorem lay_step (U P) {Z} (f : k.Fixed Z) :
    (h.lay.pass U P).leak Z ≤ₐ[k.J.v] (P.leak Z + U.leak (k.source x Z)).val := by
  rw [Hom.pass,Sub.sup_leak]
  let L := h.left.spin.image Z
  have t : k.J.Tiny (L.leak Z) := by
    xrtrop +zetaDelta only [h.left.spin_fixed f,delta_formula L Z]
  xrtrop +zetaDelta only [t, (h.lay.image U).leak_triangle L Z,
    Sub.leak_anti_right (h.lay.image U) (show Z ≤ P ⊔ Z from le_sup_right),
    Sub.leak_anti_right (h.lay.image U) (h.lay_source Z),
    h.lay.leak_image_le U (k.source x Z)]

end Duo

theorem Pane.eval_bill (h : k.Pane x) : (z.sec x).Budget k.J k.sky (z.ev k.B x) 0 :=
  (z.slot_ev k.size_B h.width (by change z.u.Mod k.len; trop)
    (by change x ≤ₐ[z.u.v] k.len; xtrop only [h])).coarsen (by trop)

theorem Duo.bill (h : k.Duo a x) : (z.sec x).Budget k.J k.sky h.lay 0 := by
  simpa only [add_zero] using! (k.sky_ver h.left.ready.mod).comp h.right.eval_bill

end OAI.NumberTheory.RankCircuits.SQ.Setup
