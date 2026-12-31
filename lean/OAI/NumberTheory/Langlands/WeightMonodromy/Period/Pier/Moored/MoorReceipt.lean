module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Pier.Moor
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Receipt

import OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Tracks.SlotLane
import OAI.NumberTheory.Langlands.LengthScale

/-! Obtain a receipt from a chamber. -/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Pier.Moored

open ArithmeticGeometry.Langlands

open Sight Restr

variable {c : Challenge} {t : ℕ} {p : Pier c t}
variable {C C' : Ac.{0}} [Abel C] [Abel C'] [Measured C] [Measured C']
  [LengthComplete C] [LengthComplete C']
variable {D : Diagram C p.req.V p.req.A p.K.G} (h : p.Moored D)
variable {P : Panel (c.Page t) C C'} (rate : P.rate = c.rate t)
  (hs : AlwaysSparse P)
variable {X : GradeSys.{0}} {M : Signals (c.Page t) X}
  {Key : Adic.Drift c.P.p → Type*} {bank : Bank X Key}
  (A : Chamber P (D.loc p.v) p.post.x M (p.K.localProj p.α) bank)

private lemma scalar {x y z : ℝ} (hy : 0 < y) (h : x ≤ y / z) : y⁻¹ * x ≤ 1 / z :=
  (mul_le_mul_of_nonneg_left h (inv_pos.mpr hy).le).trans_eq
    (by rw [← mul_div_assoc, inv_mul_cancel₀ hy.ne'])

variable [Sparse.PackingAPI]
include h rate hs A

theorem receipt :
    ∃ r : Receipt c t M, r.OK ∧ r.lens.Jensen r.ρ bank := by
  obtain ⟨lens, plate, jensen⟩ : ∃ lens : Lens X A.S p.K.G p.H,
      Nonempty (Plate P M lens (D.loc p.v) p.post.x) ∧
      lens.Jensen (p.K.localProj p.α) bank := by
    rw [← p.width_post]
    exact ⟨A.lens, ⟨A.plate⟩, A.jensen⟩
  rcases plate with ⟨R⟩
  choose low hl stitch using h.low_exists
  let r : Receipt c t M := {
    W₁ := p.W₁, S := A.S, B := p.B, γ := p.γ
    G := p.K.G, H := p.H, ρ := p.K.localProj p.α
    lens, base := p.base
    W₀ := p.W₀
    P := fun w => focusAt P _ (h.host_pos w) rate
    view := fun w => (R.view (p.req.base p.v) w).focusAt (h.host_pos w) rate
    high := p.high D
    Key := p.Key
    low := low
    coin := fun _ => h.toOk.coin }
  refine ⟨r, ⟨h.total, h.near, ?_, h.strength, p.W₁_le, p.divide,
    fun w => hs.focusAt_sparse (h.host_pos w) rate, ?_, ?_, ?_, ?_⟩, jensen⟩
  · intro d q hq
    obtain ⟨n, h₁, h₂⟩ := h.clear
    exact ⟨n,h₁,h₂.trans hq⟩
  · intro w θ
    exact ((h.tracks θ).lane R rfl rfl (h.pack θ w) (h.host_len w)).focusAt
      (h.host_pos w) rate
  · intro w θ hw
    exact ((p.high D w θ).defect_rescale (C := C) _ _).trans_le
      (scalar (h.host_pos w) (h.high_defect θ w hw))
  · intro k
    exact ((low k).defect_rescale (C := C) _ _).trans_le
      (scalar (h.host_pos p.W₀) (hl k))
  · intro k θ hθ
    have he := (stitch k θ hθ).rescale _ (inv_pos.mpr (h.host_pos p.W₀))
    rw [← mul_div_assoc, inv_mul_cancel₀ (h.host_pos p.W₀).ne'] at he
    exact he

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Pier.Moored
