module
public import OAI.NumberTheory.ShaFiniteness.Bin.Shrink
public import OAI.NumberTheory.ShaFiniteness.Fee.Nonneg
public import OAI.NumberTheory.ShaFiniteness.Rebuild.Credit

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.FS.Bin.Rack
open Filter OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR WC Stage.Obj
open OAI.NumberTheory.RankCircuits.Square (Stamp)

set_option synthInstance.maxSize 4096

variable {D : Script} [TapeTheory] {S : FS D} {b : S.Bin} {e : Gate →* Gate}
  {h : b.Respects e} (r : Rack h) (s : S.menu)

/-- The multigrading credit covers the fee in the bin. -/
theorem fee_le_credit (f) : r.cabinet.fee f ≤ b.credit f := by
  unfold credit
  by_cases hf : f.Valid S.menu
  · rw [r.cabinet.fee_eq_extra hf, S.phi_eq_pot b.H hf, S.phi_eq_pot b.H hf]
    exact r.extra_le _ _
  · rw [r.cabinet.fee_invalid hf, phi, phi, dite_eq_right hf,dite_eq_right hf,sub_self]

theorem deg_le_mass (X) :
    ((r.cabinet.slot s).can s.val.width).deg X ≤
      ↑(r.cabinet.ordinary s + b.δ * s.val.nu * b.mass) := by
  have i := (r.cabinet.slot s).integral_id
    (show s.val.width ≤ s.val.width + b.δ from le_add_of_nonneg_right b.δ_nonneg)
  refine ((i.map_inj (fun _ _ h => h) X).trans
    (r.cabinet.deg_le_mass s _ (r.surj s le_rfl) _)).trans_eq ?_
  apply congrArg
  rw [(r.cabinet.slot s).mass_width s.val.width, Plate.capacity, Cabinet.ordinary,
    show (r.cabinet.slot s).obj.vol = _ from h.slot_vol s, ← s.val.rate_mul]
  ring

/-- Uniform lower bound proportional to mesh times mass. -/
theorem fee_lb (f : Fee D) : -(b.δ * f.slot.nu * b.mass) ≤ r.cabinet.fee f := by
  by_cases hf : f.Valid r.cabinet.menu
  · rw [r.cabinet.fee_eq_extra hf]
    exact r.cabinet.extra_lb _ _ (r.deg_le_mass ⟨_,hf.mem⟩)
  · rw [r.cabinet.fee_invalid hf]
    exact neg_nonpos.mpr (mul_nonneg (mul_nonneg b.δ_nonneg f.slot.nu_pos.le) b.mass_nonneg)

end OAI.NumberTheory.ShaFiniteness.FS.Bin.Rack
