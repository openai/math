module
public import OAI.NumberTheory.RankCircuits.Echo.Aperture
public import OAI.NumberTheory.RankCircuits.Lens.Local

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


namespace Aperture

/-- A subarc of one shell. -/
@[internal,trop_unfold] def Shell (p : HPrime) (a b : ℝˢ) :=
  0 < a ∧ a ≤ b ∧ b ≤ a*p.num

@[internal] def fraction (p : HPrime) (a b : ℝˢ) := hlog (b/a) / p.log

variable {p : HPrime} {a b x y : ℝˢ}

theorem OK.shell {z : Station} {r : Aperture} (h : r.OK z) : Shell r.p r.a r.b :=
  ⟨h.pos,h.le,h.band⟩

namespace Shell

theorem sub (h : Shell p a b) (hx : a ≤ x) (xy : x ≤ y) (hy : y ≤ b) :
    Shell p x y :=
  ⟨h.1.trans_le hx,xy,hy.trans (h.2.2.trans
    (mul_le_mul_of_nonneg_right hx (by trop)))⟩

theorem left (h : Shell p a b) (hx : a ≤ x) (xb : x ≤ b) : Shell p a x :=
  h.sub le_rfl hx xb

theorem right (h : Shell p a b) (hx : a ≤ x) (xb : x ≤ b) : Shell p x b :=
  h.sub hx xb le_rfl

theorem full (p) (ha : 0 < a) : Shell p a (a*p.num) :=
  ⟨ha, le_mul_of_one_le_right ha.le (by trop), le_rfl⟩

theorem tail (h : Shell p a b) : Shell p b (a*p.num) :=
  (full p h.1).right h.2.1 h.2.2

theorem fraction_full (p) (ha : 0 < a) : fraction p a (a*p.num) = 1 := by
  rw [fraction,mul_div_cancel_left₀ _ ha.ne']
  exact div_self (by trop : p.log ≠ 0)


theorem fraction_bounds (h : Shell p a b) : 0 ≤ fraction p a b ∧ fraction p a b ≤ 1 := by
  have lo : 1 ≤ b/a := (le_div_iff₀ h.1).mpr (by simpa using h.2.1)
  have hi : b/a ≤ p.num := (div_le_iff₀ h.1).mpr (h.2.2.trans_eq (mul_comm _ _))
  have hp : 0 < p.log := by trop
  unfold fraction
  standardize with lo hi hp
  exact ⟨div_nonneg (Real.log_nonneg lo) hp.le,
    (div_le_one hp).mpr (Real.log_le_log (zero_lt_one.trans_le lo) hi)⟩

theorem fraction_add (h : Shell p a b) (hx : a ≤ x) :
    fraction p a b = fraction p a x + fraction p x b := by
  have a0 := h.1
  have x0 := a0.trans_le hx
  have b0 := a0.trans_le h.2.1
  unfold fraction
  standardize with a0 x0 b0
  rw [Real.log_div b0.ne' a0.ne', Real.log_div x0.ne' a0.ne', Real.log_div b0.ne' x0.ne']
  ring

theorem sweep {g G : Scale} (hg : g ≤ G) (pm : g.Mod p.num)
    {f : ℝˢ → ℝˢ → G.R}
    (step : ∀ {a b x}, Shell p a b → a ≤ x → x ≤ b →
        f a b ≤ₐ[G.res g.v] f a x + f x b)
    (small : ∀ {a b}, Shell p a b → b ≤ 2*a → f a b ≤ₐ[G.res g.v] 0)
    (h : Shell p a b) (l : Legal f := by legal) :
    f a b ≤ₐ[G.res g.v] 0 := by
  have ab : 1 ≤ b/a := (le_div_iff₀ h.1).mpr (by simpa using h.2.1)


  have hi : b/a ≤ p.num := (div_le_iff₀ h.1).mpr (h.2.2.trans_eq (mul_comm _ _))
  have sub {x y : ℝˢ} (hx : 1 ≤ x) (xy : x ≤ y) (hy : y ≤ b/a) :
      Shell p (x*a) (y*a) :=
    h.sub (le_mul_of_one_le_left h.1.le hx) (mul_le_mul_of_nonneg_right xy h.1.le)
      ((le_div_iff₀ h.1).mp hy)
  have t := telescope_chunk (f := fun x y => f (x*a) (y*a)) hg ab (by trop)
    (d := 1) zero_lt_one (by trop)
    (fun x y hx xy hy => by
      have := step (sub le_rfl (hx.trans xy) hy)
        (mul_le_mul_of_nonneg_right hx h.1.le) (mul_le_mul_of_nonneg_right xy h.1.le)
      rtrop only [this,hg])
    (fun x y hx xy hy d => by
      have : y*a ≤ 2*(x*a) := by cash only [hx,d,h.1]
      rtrop only [small (sub hx xy hy) this,hg])
  rw [one_mul, div_mul_cancel₀ _ h.1.ne'] at t
  rtrop only [t,hg]

end Shell
end Aperture
end OAI.NumberTheory.RankCircuits.Square
