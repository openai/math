/- Changed for OAI.NumberTheory.EllipticRank: station refactoring. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Mode

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace Params
variable (z : Params)

/-- Smallest nonnegative step count with fare at least x -/
@[internal] def step (p : HPrime) (x : ℝˢ) : ℕˢ :=
  ★[n := z.n, l := p.log](⌈x*n/l⌉₊)

theorem fare_mono (p : HPrime) (e d : ℤˢ) :
    z.fare p e ≤ z.fare p d ↔ e ≤ d := by
  have h := z.n_pos; have g := p.log_pos
  standardize with h g
  rw [div_le_div_iff_of_pos_right (by positivity), mul_le_mul_iff_left₀ g]
  exact_mod_cast Iff.rfl

theorem fare_nonneg (p : HPrime) (e : ℕˢ) : 0 ≤ z.fare p e := by
  have h : (0 : ℝˢ) ≤ ((e:ℤˢ):ℝˢ) := by standardize; positivity
  trop

theorem fare_step (p : HPrime) (x) :
    x ≤ z.fare p (z.step p x) ∧ z.fare p (z.step p x) ≤ max x 0 + p.log/z.n := by
  have h := z.n_pos; have g := p.log_pos
  standardize with h g
  simp only [Int.cast_natCast]
  constructor
  · rw [le_div_iff₀ (by positivity), ← div_le_iff₀ g]
    exact Nat.le_ceil _

  · rw [div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity),
      ← le_div_iff₀ g, add_div, div_self g.ne']
    apply le_trans _ (Nat.ceil_lt_add_one (by positivity)).le
    gcongr
    exact le_max_left _ _

@[trop_trigger hintCast] theorem fare_step_trigger (p : HPrime) (x) :
    (0 : ℝˢ) ≤ ((z.step p x:ℤˢ):ℝˢ) ∧
    x ≤ z.fare p (z.step p x) ∧ z.fare p (z.step p x) ≤ max x 0 + p.log/z.n :=
  ⟨by standardize; positivity, z.fare_step p x⟩

theorem step_sharp {p} (hp : z.Has p) {x} (hx : 0 ≤ x) :
    z.fare p (z.step p x) =ₐ[z.sharp.v] x := by trop

theorem step_approx {p} (hp : z.Has p) {x} (hx : 0 ≤ x) :
    z.fare p (z.step p x) =ₐ[z.G.v] x := by trop

end Params
end OAI.NumberTheory.RankCircuits.Square
