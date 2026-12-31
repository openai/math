module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Store
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Store.Lag
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Grain.Law.Saturation
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
Lag bounds for masks in wide slabs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

namespace Site

variable {A Y : Type} {s : Site A Y}

theorem Regular.h_mul (r : s.Regular) (x) : s.h x * s.L = s.here x :=
  div_mul_cancel₀ _ r.pos.ne'

theorem Regular.raise (r : s.Regular) {x : Option A → ℝ} (hx : 0 ≤ x)
    {a b} (ab : a ≤ b) (j J) :
    j ≤ j + s.h x + 2*(b-a) / s.ν J :=
  (le_add_of_nonneg_right (div_nonneg (s.here_nonneg hx) r.pos.le) :
    j ≤ j + s.h x).trans
    (le_add_of_nonneg_right
      (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ab)) (r.ν_pos _).le))

end Site

variable {A Y : Type} [Fintype A] {C : Ac} [Abel C] [Measured C]
  {P : Slabs C A} {s : Site A Y} {g : ∀ H, Grain Y (P.slab H)}
variable [Finite Y] [Nonempty Y]

namespace Store

variable (L : Store P s g) {H K : ℝ} {x : Option A → ℝ}
  {p : A} {J : Band Y}
include L
variable {i j k a b : ℝ}

private theorem slice (hx : Increment H K x) (hi : 0 ≤ i) (hj : i ≤ j)
    (wide : j*s.L ≤ K) (hJ : s.Fits J) (ab : a ≤ b) :
    let R := g K i
    let V := g K j J a b
    let D := s.period J.left
    let S := fun E => ((P.shrink H K x).seg a b).push (g H j E a b)
    R J a b = R D a b ⊓ V ∧ S J = S D ⊓ V := by
  dsimp only
  have cover : J ⊔ s.period J.left \ J = s.period J.left :=
    sup_sdiff_cancel_right hJ.le_period
  have ok : s.Fits (J ⊔ s.period J.left \ J) := by rw [cover]; exact L.site.fits _
  have part := ok.down le_sup_right
  have m := L.grain hx.small
  have j0 := hi.trans hj
  have dj := (m.disjoint L.site j0 wide ok disjoint_sdiff_self_right ab).symm
  rw [← cover]
  constructor
  · rw [m.split hi ok, sup_inf_assoc_of_le _ (m.mono hi hj le_rfl hJ a b),
      (dj.mono_left (m.mono hi hj le_rfl part a b)).eq_bot, sup_bot_eq]
  · rw [(L.grain hx.big).split j0 ok, Mor.push_sup,
      sup_inf_assoc_of_le _ ((L.step hx).push j0 hJ a b),
      (dj.mono_left ((L.step hx).push j0 part a b)).eq_bot, sup_bot_eq]

theorem slide1 (hx : Increment H K x) (hi : 0 ≤ i) (hj : i ≤ j)
    (hh : i ≤ s.h x) (wide : j*s.L ≤ K)
    (hJ : s.Fits J) (ab : a ≤ b) (hc : b-a ≤ (s.h x - i) * s.ν J) :
    ((P.shrink H K x).seg a b).push (g H j J a b) ≤ g K (j-i) J a b := by
  cases hp : s.addr with
  | none =>
    have e : s.h x = 0 := by simp [Site.h, Site.here, hp]
    rw [(hh.trans e.le).antisymm hi, sub_zero]
    exact (L.step hx).push (hi.trans hj) hJ a b
  | some p =>
    have sub := sub_nonneg.mpr hj
    have le := sub_le_self j hi
    obtain ⟨r, s'⟩ := L.slice hx sub le wide hJ ab
    dsimp only at s'
    rw [r, s']
    refine inf_le_inf ?_ le_rfl
    obtain ⟨_, hy, eq⟩ := L.sole hx hp (hi.trans hj) (L.site.fits J.left) a b
    rw [eq]
    apply L.lag1 hp hy (hi.trans hj) sub
      ((mul_le_mul_of_nonneg_right le L.site.pos.le).trans wide) ab
    rw [← L.site.h_mul]
    unfold Site.ν at hc
    linarith only [hc]

theorem slide2 (hx : Increment H K x) (hj : 0 ≤ j)
    (wide : k*s.L ≤ K) (hJ : s.Fits J) (ab : a ≤ b)
    (hk : k = j + s.h x + 2*(b-a) / s.ν J) :
    g K j J a b ≤ ((P.shrink H K x).seg a b).push (g H k J a b) := by
  have le : j ≤ k := hk.symm ▸ L.site.raise hx.nonneg ab j J
  cases hp : s.addr with
  | none =>
    rw [(L.step hx).onto (by rw [Site.here, hp]; rfl) (hj.trans le) hJ]
    exact (L.grain hx.small).mono hj le le_rfl hJ a b
  | some p =>
    obtain ⟨r, s'⟩ := L.slice hx hj le wide hJ ab
    dsimp only at s'
    rw [r, s']
    refine inf_le_inf ?_ le_rfl
    obtain ⟨_, hy, eq⟩ := L.sole hx hp (hj.trans le) (L.site.fits J.left) a b
    rw [eq]
    apply L.lag2 hp hy (hj.trans le) hj wide ab
    have e := div_mul_cancel₀ (2*(b-a)) (L.site.ν_pos J).ne'
    rw [hk, ← L.site.h_mul]
    unfold Site.ν at *
    linarith only [e]

end Store
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
