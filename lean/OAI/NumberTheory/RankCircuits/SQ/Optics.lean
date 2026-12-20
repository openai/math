/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.PortLeak
public import OAI.NumberTheory.RankCircuits.SQ.Wide

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes

variable {z : Station} (k : Setup z) {s : Slot}

variable {U V : (z.X s).Sub} {X Y : k.space.Sub}

theorem scan_mono (s) : Monotone (k.scan s) := (k.port s).read_mono k.sky (k.scope s)

@[simp] theorem scan_bot (s) : k.scan s ⊥ = ⊥ :=
  (k.port s).read_bot k.sky (k.scope s)

theorem read_mono (hs : z.Live s) : Monotone (k.read s) := by
  intro A B h
  rw [← k.read_slot hs 0 k.ready_coat, ← k.read_slot hs 0 k.ready_coat]
  exact (k.port s).read_mono _ (k.eye s k.coat) (by legal) h

theorem read_bot (hs : z.Live s) : k.read s ⊥ = ⊥ := by
  rw [← k.read_slot hs 0 k.ready_coat, Correction.Port.read_bot]

theorem paid_bot (s) : k.Paid s ⊥ := by rw [Paid,Bundle.d_bot]; rtrop

theorem depict_bot (hs : z.Live s) : k.Depicts s ⊥ ⊥ :=
  ⟨ScalarStableFor.bot,k.paid_bot s,by rw [scan_bot, read_bot _ hs]; simp; rtrop⟩

theorem Depicts.gap_len {k : Setup z} {Z} (h : k.Depicts s Z U) :
    k.f.Tiny (((k.scan s Z).delta (k.read s U)).val / k.len) :=
  h.gap

variable [Soundness]

theorem car (hs : s.Good k.f) : k.Carrier s := Soundness.carrier k hs

variable (hs : s.Good k.f)
include hs

theorem mod_body_pos (A) : k.f.Mod (max 0 ((k.body s 0).d A : ℝˢ)) := by
  xtrop [k.body_upper hs k.f.mod_zero A]

theorem paid_top : k.Paid s ⊤ := by
  rw [Paid, Bundle.d_top]
  xtrop only [k.body_vol hs k.f.mod_zero, k.mod_base_vol hs k.f.mod_zero]

theorem scan_top : k.scan s ⊤ = ⊤ := (k.car hs).scan_top

theorem read_top : k.read s ⊤ = ⊤ := (k.car hs).read_top

theorem depict_top : k.Depicts s ⊤ ⊤ :=
  ⟨ScalarStableFor.top,k.paid_top hs,by rw [scan_top _ hs, read_top _ hs]; simp; rtrop⟩

theorem scan_dim (hx : k.Fixed X) :
    (k.scan s X).dim.val =ₐ[k.T.v] X.dim.val * s.nu :=
  (k.car hs).scan_dim hx

theorem dim_screen : (k.screen s).dim.val =ₐ[k.T.v] k.len * s.nu := by
  have t := k.scan_dim hs ScalarStableFor.top
  rw [scan_top _ hs,Sub.dim_top,Sub.dim_top] at t
  xrtrop

theorem mod_screen : k.T.Mod (k.screen s).dim := by
  xtrop [k.dim_screen hs]

theorem scan_leak (hx : k.Fixed X) (hy : k.Fixed Y) :
    (k.scan s X).leak (k.scan s Y) ≤ₐ[k.T.v] (X.leak Y).val * s.nu := by
  have h : (k.scan s X).leak (k.scan s Y) ≤
      (k.scan s (X ⊔ Y)).dim - (k.scan s Y).dim :=
    (k.port s).leak_upper k.sky (k.scope s) X Y
  xrtrop -triggers only [k.scan_dim hs (hx.sup hy),k.scan_dim hs hy,X.leak_eq Y,h]

theorem scan_leak_back (hx : k.Fixed X) (hy : k.Fixed Y) :
    (X.leak Y).val * s.nu ≤ₐ[k.T.v]
      ((k.scan s X).leak (k.scan s Y)).val - k.globalSec.d X - k.globalSec.d Y := by
  by_cases h : k.T.Mod (k.sky.d X) ∧ k.T.Mod (k.sky.d Y)
  · have h := (k.port s).leak_lower k.sky (k.scope s) X Y (by trop) (by trop)
    unfold scan
    have d := k.scan_dim hs (hx.sup hy)
    have e := k.scan_dim hs hy
    unfold scan at d e
    xrtrop only [d,e,X.leak_eq Y,h,k.sky_upper (X ⊓ Y),k.sky_upper (X ⊔ Y),
      k.sky_d X,k.sky_d Y]
  · xrtrop (effort := 2000000) only [h,k.sky_d X,k.sky_d Y,k.globalSec_upper Y,k.globalSec_upper X,hs,k.dim_space]

variable {k}

theorem Paid.base (hu : k.Paid s U) : k.f.Mod ((z.slot s 0 k.base).d U) :=
  k.mod_of_body hs k.f.mod_zero hu

theorem Paid.stable (hu : k.Paid s U) : z.Stable s k.f U :=
  k.body_stable hs k.f.mod_zero hu

theorem Paid.invariant (hu : k.Paid s U) {x : z.k.K}
    (hx : k.W.Mod (z.price (z.scalar x))) :
    (z.ver s (z.scalar x)).image U ⊆ₐ[k.f] U :=
  (k.car hs).invariant hu hx

theorem Paid.read_dim (hu : k.Paid s U) :
    (k.read s U).dim.val / k.len =ₐ[k.f.v] (z.rad s).hl s U :=
  (k.car hs).read_dim hu

theorem Paid.sort (hu : k.Paid s U) (hv : k.Paid s V) :
    k.Paid s (U ⊓ V) ∧ k.Paid s (U ⊔ V) := by
  xrtrop only [hu,hv,k.mod_body_pos hs (U ⊓ V),k.mod_body_pos hs (U ⊔ V),
    (k.body s 0).super U V]

theorem Paid.inf (hu : k.Paid s U) (hv : k.Paid s V) : k.Paid s (U ⊓ V) :=
  (hu.sort hs hv).1

theorem Paid.sup (hu : k.Paid s U) (hv : k.Paid s V) : k.Paid s (U ⊔ V) :=
  (hu.sort hs hv).2

theorem Paid.read_leak (hu : k.Paid s U) (hv : k.Paid s V) :
    ((k.read s U).leak (k.read s V)).val / k.len
      =ₐ[k.f.v] ((z.rad s).hl s (U ⊔ V)).val - (z.rad s).hl s V := by
  have u := (k.port s).leak_upper (z.slot s 0 k.base) (k.eye s k.base) U V
  have l := (k.port s).leak_lower (z.slot s 0 k.base) (k.eye s k.base) U V
    (by trop only [hu.base hs]) (by trop only [hv.base hs])
  have live : z.Live s := by trop
  simp only [k.read_slot live 0 k.ready_base] at u l
  have d := hu.sup hs hv
  xrtrop only [u,l,hu.base hs,hv.base hs,d.base hs,(hu.inf hs hv).base hs,
    d.read_dim hs,hv.read_dim hs]

end OAI.NumberTheory.RankCircuits.SQ.Setup
