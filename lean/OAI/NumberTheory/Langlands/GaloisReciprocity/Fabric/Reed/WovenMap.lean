module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Woven

/-!
# Isomorphisms and cylinders for panels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  (r : Reed A) {X : B.R.N}

variable {Y : B.R.N}

private theorem woven_map (j : (duo T).pred X → (duo T).pred Y)
    (f : r.Pan X → r.Pan Y) (hf : Continuous f)
    (h : ∀ s : Motif T X, r.pan (s.map id j) = f (r.pan s))
    {x : r.Pan X} (hx : r.Woven x) : r.Woven (f x) := by
  obtain ⟨s,a⟩ := hx.approx
  apply r.isClosed_woven.mem_of_tendsto ((hf.tendsto x).comp a)
  filter_upwards with n
  change r.Woven (f _)
  rw [← h]
  exact r.woven_pan _

variable [r.M.R.IsDense] [r.M.R.FormComplete]

theorem iso_red (e : IsoA X Y) (p : Profile T.K) (x : (duo T).pred X) :
    r.M.panIso e (r.red p x) = r.red p ((duo T).map e.hom x) := by
  rw [red, Lines.redSlot, r.M.panIso_widen _ (r.L.bound_slot ..), Lines.slot, r.M.panIso_panel]

theorem pan_iso (e : IsoA X Y) (s : Motif T X) :
    r.pan (s.map id ((duo T).map e.hom)) = r.M.panIso e (r.pan s) := by
  induction s with
  | red => exact (r.iso_red ..).symm
  | join _ _ h k => rw [Stencil.map, pan_join, pan_join, map_sup, h, k]
  | meet _ _ h k => rw [Stencil.map, pan_meet, pan_meet, map_inf, h, k]

theorem red_cyl (p : Profile T.K) (x : (duo T).pred X) (Y : B.R.N) :
    r.red p ((duo T).ten.cyl Y x) = r.M.tenPan (r.red p x) ⊤ := by
  have h := r.M.widen_cyl (r.L.bound_slot p _) x Y
  rw [Lines.slot, r.M.tenPan_panel_top] at h
  exact h

theorem red_lcyl (p : Profile T.K) (X : B.R.N) (y : (duo T).pred Y) :
    r.red p ((duo T).ten.lcyl X y) = r.M.tenPan ⊤ (r.red p y) := by
  have h := r.M.widen_lcyl X (r.L.bound_slot p _) y
  rw [Lines.slot, r.M.tenPan_top_panel] at h
  exact h

theorem pan_cyl (s : Motif T X) (Y : B.R.N) :
    r.pan (s.map id ((duo T).ten.cyl Y)) = r.M.tenPan (r.pan s) ⊤ := by
  induction s with
  | red => exact r.red_cyl ..
  | join _ _ h k =>
    rw [Stencil.map, pan_join, pan_join, h, k]
    exact ((r.M.tenPan_right X _).sup ..).symm
  | meet _ _ h k =>
    rw [Stencil.map, pan_meet, pan_meet, h, k]
    exact ((r.M.tenPan_right X _).inf ..).symm

theorem pan_lcyl (X : B.R.N) (s : Motif T Y) :
    r.pan (s.map id ((duo T).ten.lcyl X)) = r.M.tenPan ⊤ (r.pan s) := by
  induction s with
  | red => exact r.red_lcyl ..
  | join _ _ h k =>
    rw [Stencil.map, pan_join, pan_join, h, k]
    exact ((r.M.tenPan_left _ Y).sup ..).symm
  | meet _ _ h k =>
    rw [Stencil.map, pan_meet, pan_meet, h, k]
    exact ((r.M.tenPan_left _ Y).inf ..).symm

variable {r} {x : r.Pan X} {y : r.Pan Y}

theorem Woven.iso (hx : r.Woven x) (e : IsoA X Y) : r.Woven (r.M.panIso e x) :=
  r.woven_map _ _ (r.M.continuous_panIso e) (r.pan_iso e) hx

theorem Woven.cyl (hx : r.Woven x) (Y : B.R.N) :
    r.Woven (r.M.tenPan x (⊤ : r.Pan Y)) :=
  r.woven_map _ _ (r.M.tenPan_right X _).continuous (fun s => r.pan_cyl s Y) hx

theorem Woven.lcyl (hy : r.Woven y) (X : B.R.N) :
    r.Woven (r.M.tenPan (⊤ : r.Pan X) y) :=
  r.woven_map _ _ (r.M.tenPan_left _ Y).continuous (r.pan_lcyl X) hy

variable {p : Profile T.K}

theorem Fits.iso (hx : r.Fits p x) (e : IsoA X Y) : r.Fits p (r.M.panIso e x) :=
  ⟨hx.woven.iso e, (r.M.panIso_panel e (r.L.curtain p)).symm.trans_le
    ((r.M.panIso e).monotone hx.le)⟩

theorem Fits.cyl (hx : r.Fits p x) (Y : B.R.N) :
    r.Fits p (r.M.tenPan x (⊤ : r.Pan Y)) :=
  ⟨hx.woven.cyl Y, (r.M.tenPan_panel_top X Y (r.L.curtain p)).symm.trans_le
    (r.M.tenPan_mono hx.le le_rfl)⟩

theorem Fits.lcyl (hy : r.Fits p y) (X : B.R.N) :
    r.Fits p (r.M.tenPan (⊤ : r.Pan X) y) :=
  ⟨hy.woven.lcyl X, (r.M.tenPan_top_panel X Y (r.L.curtain p)).symm.trans_le
    (r.M.tenPan_mono le_rfl hy.le)⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
