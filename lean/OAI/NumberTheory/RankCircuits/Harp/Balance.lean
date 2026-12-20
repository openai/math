/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Tempo

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096

open ScaleSeq
namespace Harp

/-- The grid proxy dominates trace in Gram order. -/
theorem reverse_reserve :
    ∃ C : Tile ⟶ᵢ Gram, ∀ b,
      (hedge * m⁻¹) • covary b + C b * htrans (C b) = 1 := by
  suffices ∀ b, ∃ R : Gram,
      (hedge * m⁻¹) • covary b + R * htrans R = 1 by
    standardize with this; exact Classical.skolem.mp this
  intro b
  have p : 0 ≤ hedge * m⁻¹ := by trop
  have h : hedge * m⁻¹ * hfrob (hm (brace b)) ^ 2 ≤ 1 := by trop [brace_size b]
  unfold covary
  generalize hm (brace b) = A at *
  standardize with p h
  obtain ⟨R,_,k⟩ := gram_sub 1 A p (by simpa only [inv_one,Units.val_one,mul_one] using h)
  exact ⟨R, by simpa using k⟩

end Harp

namespace Archive

open Arena Dynamo Harp
variable (z : Archive) [z.Ukulele]

open ScaleSeq Stencil MatTrop
variable {g : Scale} {r : Row} {t : ℝˢ} {X Y : z.Z.Pt}
  {Z : Pin → z.Z.Pt} {L : Loss z.Z}
  {v : Cols} {q : ℝˢ} {T : Pick z.E} {s : Stencil} {x y : Vec}

namespace Recital

variable [z.PitchEngine]
variable {z} (a : z.Recital g r t X)

include a

theorem reverse :
    0 ≤ₐ[g.v] (z.rowBank r t X).val - hedge * (z.rowSum r t X).val := by
  obtain ⟨C,h⟩ := reverse_reserve
  have := a.zone.small
  refine (a.costs_bank.sub (a.costs_sum.scale hedge (by trop [a.zone]))).nonneg_gram
    (fun k b i => C b i k) (fun b i j => ?_)
  have e : (1 : Gram) i j = hedge * m⁻¹ * covary b i j +
      (C b * htrans (C b) : Gram) i j := by
    rw [← h b]; standardize; rfl
  rw [e,rows_gram,← mul_assoc,add_sub_cancel_left]
  trop

theorem proxy_dominates :
    z.harp.dense (ign z.E r t) X ≤ₐ[g.v] z.harp.dense (proxy z.E r t) X := by
  have k := a.reverse
  have e : (z.rowSum r t X).val ≤ₐ[g.v] Q 900 * (z.rowBank r t X).val := by
    unfold hedge at k
    xtrop +cash only [a.zone,k]
  rw [ign,proxy,Instrument.dense,Instrument.band_add,Instrument.band_add,Instrument.band_scale,
    Loss.add_apply,Loss.add_apply, Loss.smul_apply,max_eq_left (by rtrop)]
  change ((z.rowSum r t X) + z.penLoss r X).val ≤ₐ[g.v]
    (topS.res (Q 900) * z.rowBank r t X + z.penLoss r X).val
  simp only [Scale.R.val_add,Scale.R.val_mul]
  xrtrop only [a.zone,e,a.costs_bank.mod]

end Recital

end Archive
end OAI.NumberTheory.RankCircuits
