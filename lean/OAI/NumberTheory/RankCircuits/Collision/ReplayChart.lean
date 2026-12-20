/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Headliner
public import OAI.NumberTheory.RankCircuits.Collision.Ticketed
public import OAI.NumberTheory.RankCircuits.Collision.PatchKit

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Prism Square Igneous Freeze VF ScaleSeq Por Assembly Window

variable [PlaceAPI]
variable {z : Archive} {F : Cab z} {ξ ε : ℝˢ} (R : Compass F ξ ε)

section
omit [PlaceAPI]

lemma jit_pass (i : lane) (w) : jit (pass w i) = jit i := by
  unfold jit pass
  congr 1; standardize; rfl

lemma sign_pass (d : Recipe) (χ : Color) (q : PPIdx)
    (h : d.rank = true → χ = clear) (i : lane) :
    sign d (pass (twang χ q.1 (ppow q)) i) = hue χ q * sign d i := by
  rw [hue_twang]
  cases e : twang χ q.1 (ppow q)
  · simp
  have hr : d.rank ≠ true := by intro r; simp [h r] at e
  have l : isnd (pass true i) = std true ↔ isnd i ≠ std true := by
    unfold pass; standardize; simp
  simp [sign,hr,l]

end

namespace Compass
variable (C : Chart R.dial)

lemma low_pitch {a} (h : C.Hit a) {x} (p : HasSt (C.lo a) x) :
    Pitch (C.lowSlot ε a).a x := by
  rw [Slot.a,C.lowSlot_I h,Chart.low,fence.a C.mesh.short.1]
  exact ((near_real.mpr p).map Real.continuous_exp.continuousAt).almost

lemma high_pitch {a} (h : C.Hit a) {x} (p : HasSt (C.hi a) x) :
    Pitch (C.highSlot ε a).a x := by
  rw [Slot.a,C.highSlot_I h,Chart.high,fence.a C.mesh.short.1]
  exact ((near_real.mpr p).map Real.continuous_exp.continuousAt).almost


lemma ticketed [SQ.Passage] (u : Por.Span F ξ ε) (hp : C.p.1 ∈ airspace z)
    (d : Recipe) (j : d.Run) (ql : Bandpass d C.q) (qr : Bandpass d C.r)
    {χ} (hc : Allowed z χ) (hr : d.rank = true → χ = clear) :
    R.Ticketed C d j χ hp := by
  intro a n hit rise px py
  have S : Session R (C.grove a) := ⟨hp,R.grove_well C a⟩
  obtain ⟨hs,ht⟩ := C.tags R.tangent.1 hit n rise
  have ij := C.step n
  have l := S.patch_lo u hs ht ij
  have h := S.patch_hi u hs ht ij
  let P : Phrase := ⟨d,C.q,j,ql⟩
  let Q : Phrase := ⟨d,C.r,j,qr⟩
  obtain ⟨W,lg,floor,mean⟩ := (S.lo hs ht ij).sponsor (S.hi hs ht ij)
    (P:=P) (Q:=Q) (C.low_sub hit) (C.high_sub hit)
    (a:=pass (twang χ C.p.1 (ppow C.p)))
    (l.anchor χ).cable (h.cable (ppow C.p) hc rfl)
    l.console h.console (S.lensCross hs ht ij)
    rfl rfl (R.low_pitch C hit px) (R.high_pitch C hit py)
  refine ⟨W,lg,fun i => ?_,mean⟩
  rw [Chart.floor,← sign_pass d χ C.p hr]
  have v := floor i
  unfold Phrase.tone note at v
  rw [jit_pass] at v
  exact v

end Compass
end OAI.NumberTheory.RankCircuits.Collision
