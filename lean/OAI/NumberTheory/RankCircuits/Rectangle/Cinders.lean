/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
/- Based on seed OAI.NumberTheory.RankCircuits.Rectangle.Rates, changed for OAI.NumberTheory.EllipticRank. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Rates
public import OAI.NumberTheory.RankCircuits.Rectangle.Pages

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096

namespace Params
variable (z : Params)

@[internal] def coal (p : HPrime) : ℝˢ :=
  ★[x := z.k.diff p, y := p.log](if x = 0 then 0 else 2*(x+y))

@[trop_trigger coal] theorem coal_bounds (p : HPrime) :
    0 ≤ z.coal p ∧ z.coal p ≤ 2 * (z.k.diff p + p.log) := by
  have a := z.k.diff_nonneg p
  have b := p.log_pos
  standardize with a b
  push_cast
  split <;> constructor <;> linarith

lemma fare_coal (s : Slot) (p : HPrime) :
    z.fare p (z.sepBill s p) ≤ (s.t + 1/z.n) * z.coal p := by
  by_cases h : z.k.diff p = 0
  · standardize with h; simp [h]
  · exact le_trans (z.sepBill_le s p).2 (by
      standardize with h
      rw [ite_eq_right h]
      exact le_of_eq (by ring))

end Params

namespace Factory
variable (z : Factory) {s : Slot} {p : HPrime}
variable (hs : z.Live s) (hp : z.Has p)
include hs hp

theorem cost_sep_le :
    z.cost s p .sep ≤ z.G.res (s.t * s.nu * z.coal p) := by
  have he : z.d.Mod (z.load (z.sepBill s p)) := by trop
  have h := z.cost_mono hs hp (z.valid_sep.twist he) z.valid_canon (z.sub_sep s p)
  rw [z.cost_twist hs hp z.valid_sep he, z.cost_canon hs hp, sub_nonpos] at h
  refine h.trans ?_
  have i := mul_le_mul_of_nonneg_right (z.fare_coal s p) s.nu_pos.le
  rw [mul_right_comm s.t, ← show (s.t+1/z.n)*z.coal p*s.nu -
      1/z.n*z.coal p*s.nu = s.t * z.coal p * s.nu by ring]
  rtrop

theorem cost_ratio_le :
    z.cost s p .ratio ≤ z.cost s p .sep + z.G.res (s.t * p.log * s.nu) := by
  have he : z.d.Mod (z.load (z.ratioBill s)) := by trop
  have h := z.cost_mono hs hp (z.valid_ratio.twist he) z.valid_sep (z.sub_ratio s p)
  rw [z.cost_twist hs hp z.valid_ratio he, sub_le_iff_le_add] at h
  refine h.trans (add_le_add le_rfl ?_)
  rw [z.fare_eq]
  have b : z.G.res (z.load (z.ratioBill s)) = z.G.res s.t := by rtrop
  rw [Scale.res_mul, Scale.res_mul, b, ← Scale.res_mul, ← Scale.res_mul]
    <;> first | exact le_rfl | trop


theorem cost_bounds {m} (hm : z.Valid m) :
    let c := z.cost s p m + z.G.res (z.fare p m.shift * s.nu)
    0 ≤ c ∧ c ≤ z.G.res (s.t * s.nu * (z.coal p + p.log)) := by
  have l := z.cost_mono hs hp (z.valid_canon.twist hm) hm
    (z.sub_shape (by simp; exact m.shape_min) (by simp) s p)
  rw [z.cost_twist hs hp z.valid_canon hm, z.cost_canon hs hp] at l
  have u := z.cost_mono hs hp hm (z.valid_ratio.twist hm)
    (z.sub_shape (by simp; exact m.shape_max) (by simp) s p)
  rw [z.cost_twist hs hp z.valid_ratio hm, le_sub_iff_add_le] at u
  refine ⟨sub_le_iff_le_add.mp l, u.trans ((z.cost_ratio_le hs hp).trans ?_)⟩
  refine (add_le_add (z.cost_sep_le hs hp) le_rfl).trans ?_
  rw [ ← Scale.res_add (by trop) (by trop)]
  exact le_of_eq (congrArg z.G.res (by ring))

theorem mod_cost {m} (hm : z.Valid m) : z.d.Mod (z.cost s p m).val := by
  obtain ⟨l,u⟩ := z.cost_bounds hs hp hm
  rtrop



end Factory
end OAI.NumberTheory.RankCircuits.Square
