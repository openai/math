module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Shot
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.DeviceTensor

/-!
# Seeing emitted output
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable {ι : Type} {rel : ι → ι → Prop}
variable [NeutralTensor R] {p : Bank R rel} {S : Cell rel A}

open Link BS

lemma Shot.see_emit [Fintype ι] [Nonempty ι] {Z : Reg R}
    (g : Shot A Z) (ok : g.Ok) (d : Device R rel)
    (S : Cell rel A) (Y : Fleet rel B) {r : ℝ} (hr : 0 < r) :
    (g.see (d.emit S r Y)).scale r =
      (d.put (Y.tensor ((g.fleet ok S.x).scale r))).mv (assoc ..).symm := by
  let V := S.x.scale r
  let W : Fleet rel Z := .const (g.b.scale r) (ok.free.scale _) (ok.simple.scale _)
  have e :
      Y.tensor ((g.fleet ok S.x).scale r) =
        ((Y.tensor V).tensor W).mv (assoc .. ≫ᵢ g.act.before B) := by
    apply Fleet.ext
    intro i
    simp only [Fleet.mv_apply, Fleet.tensor_apply, Fleet.scale_apply, fleet_apply]
    rw [scale_view, mv_seq, mv_assoc, mv_before]
    rfl
  rw [e, ← d.mv_put, d.put_tensor]
  rw [scale_see, Device.emit, ← mv_scale, scale_scale _ (inv_pos.mpr hr).le hr.le,
    mul_inv_cancel₀ hr.ne', scale_one, see, ← mv_after]
  change (((d.put (Y.tensor V)) ⊗ₛ g.b.scale r).mv _).mv
    (assoc .. ≫ᵢ g.act.before _) = _
  routing

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
