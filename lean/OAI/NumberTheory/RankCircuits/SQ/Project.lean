/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Command

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes

variable {z : Station} (k : Setup z) {s : Slot}

/-- Reading a global-length or other section. -/
def lensEye (s : Slot) (x) : (k.port s).Sensor (z.Vy x) :=
  fun i => (k.hi s i).comp (z.ey k.B (k.prime i) x)

def project (s : Slot) (x) :=
  (k.port s).read (z.sec x) (k.lensEye s x)

@[legal] theorem legal_lensEye : Legal k.lensEye := by unfold lensEye; legal
@[legal] theorem legal_project : Legal k.project := by unfold project; legal

theorem carries_scope (s : Slot) {x} (hx : z.Width x) :
    Correction.Carries (z.sec x) (k.lensEye s x) k.sky (k.scope s)
      (z.ev k.B x) (fun _ => Hom.id _) where
  compat i := ⟨_, z.slot_spec_ev k.live_B (k.has i) hx _, by rw [Hom.id_comp]; rfl⟩

theorem carries_lo (hs : z.Live s) {x} (hx : z.Width x) :
    Correction.Carries (z.sec x) (k.lensEye s x) (z.slot s x .canon)
      (k.eye s .canon) (z.ev s x)
      (fun i => k.act s i (z.powMat k.p₀ k.offset)) where
  compat i := by
    refine ⟨_, z.slot_spec_ev hs (k.has i) hx _, ?_⟩
    change (k.act s i _).comp ((k.hi s i).comp (z.ey k.B (k.prime i) x)) =
      (k.tuned s i .canon).comp (z.ey s (k.prime i) x)
    rw [k.tuned_canon hs, Hom.comp_assoc, k.lo_ey hs hx]

theorem project_eval (s : Slot) {x} (hx : z.Width x) (Z) :
    k.project s x Z ≤ k.scan s ((z.ev k.B x).image Z) := by
  have h := (k.carries_scope s hx).image Z
  rw [(k.port s).identity, ← Iso.hom_refl, Iso.image_refl] at h
  exact h

theorem project_low (hs : z.Live s) {x} (hx : z.Width x) (Z) :
    (k.command s (z.powMat k.p₀ k.offset)).image (k.project s x Z)
      ≤ k.read s ((z.ev s x).image Z) := by
  rw [← k.read_slot hs x k.ready_canon]
  exact (k.carries_lo hs hx).image Z

theorem project_eq_scan (s : Slot) (Z) :
    k.project s k.len Z ≡ₐ[k.J] k.scan s Z := by
  have c := k.carries_scope s k.live_B.mu
  rw [z.ev_self k.live_B] at c
  have d := c.delta_image k.globalSec_sky (Iso.refl _).bijective (by trop) Z
  rw [(k.port s).identity, ← Iso.hom_refl, Iso.image_refl, ← Iso.hom_refl, Iso.image_refl] at d
  change ((k.scan s Z).delta (k.project s k.len Z)).val ≤ₐ[k.J.v]
    0 + k.sky.vol - k.globalSec.vol at d
  rw [k.globalSec_vol, Sub.delta] at d
  rw [EqAt, Sub.leAt_eye, Sub.leAt_eye]
  xrtrop only [d,k.sky_vol]

variable [Soundness] (hs : s.Good k.f) {X Y : k.space.Sub} {U : (z.X s).Sub}
include hs

theorem scan_close (fixed : k.Fixed X) (close : X ≡ₐ[k.J] Y) :
    k.scan s X ⊆ₐ[k.T] k.scan s Y := by
  rw [Sub.leAt_eye]
  xrtrop only [k.scan_leak hs fixed (fixed.congr close),close.1.tiny,hs]

/-- If evaluation lands, high reading lands in low reading. -/
theorem scan_lands (fixed : k.Fixed X)
    (h : (z.ev s k.len).image X ⊆ₐ[k.J] U) :
    k.scan s X ⊆ₐ[k.T] k.read s U := by
  let K := (z.ev s k.len).stop X U
  have near : X ≡ₐ[k.J] K := by
    refine ⟨Sub.leAt_iff.mpr (fun _ hx => ?_),.of_le (Hom.stop_le ..)⟩
    exact Sub.mem_inf.mpr ⟨hx,Sub.leAt_iff.mp (Hom.image_leAt.mp h) hx⟩
  let A := z.powMat k.p₀ k.offset
  have ha : z.ReadyVer k.J A := ⟨z.ok_powMat .., by xtrop only [] unfold [A]⟩
  have va := (z.action k.live_B).toVertAction
  let u : k.space.Aut := ⟨z.ver k.B A, va.pow_bijective (by trop only [ha.mod])⟩
  have eq : X ≡ₐ[k.J] (u.image K) :=
    near.trans ((fixed.congr near).pow_eq va (by trop) (by trop)).symm
  apply (k.scan_close hs fixed eq).trans
  have m : k.scan s (u.image K) ⊆ₐ[k.T] (k.command s A).image (k.scan s K) := by
    have e := k.scan_ver s ha (u := u) rfl K
    rw [Sub.leAt_eye]
    unfold Sub.delta at e
    xrtrop only [e]
  have n : (k.command s A).image (k.scan s K) ⊆ₐ[k.T]
      (k.command s A).image (k.project s k.len K) := by
    rw [Sub.leAt_eye]
    xrtrop only [(k.project_eq_scan s K).2.tiny,
      (k.command s A).leak_image_le (k.scan s K) (k.project s k.len K)]
  have live : z.Live s := by trop
  apply (m.trans n).trans
  exact .of_le ((k.project_low live k.live_B.mu K).trans
    (k.read_mono live (Hom.image_stop ..)))

/-- Portrayal from evaluation incidence at global width plus a
length upper bound. -/
theorem depicts_eval (fixed : k.Fixed X) (paid : k.Paid s U)
    (land : (z.ev s k.len).image X ⊆ₐ[k.J] U)
    (size : ((z.rad s).hl s U).val ≤ₐ[k.f.v] X.dim.val / k.len * s.nu) :
    k.Depicts s X U := by
  refine ⟨fixed,paid,?_⟩
  change k.f.Tiny (_ / k.len)
  unfold Sub.delta
  have h := (k.scan s X).leak_eq (k.read s U)
  rw [sup_comm] at h
  xrtrop only [(k.scan_lands hs fixed land).tiny,size,k.scan_dim hs fixed,paid.read_dim hs,
    h,(k.read s U).leak_eq (k.scan s X)]

end OAI.NumberTheory.RankCircuits.SQ.Setup
