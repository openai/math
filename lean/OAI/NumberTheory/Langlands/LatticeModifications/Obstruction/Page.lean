module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Block.Pack
public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Lamp
public import OAI.NumberTheory.Langlands.Recording.Layers.LayersTotal

/-!
# Single readings: law, conservation, slot caps and response
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction

open Recording Block
open scoped Ac
variable {C D M : Ac.{0}} [Tensor C] [Tensor D] [Abel C] [Abel D] [Abel M] [Measured D]
    {W : Backstage C M} {f : TFun C D}
    {J L : Type} [Fintype J] [Fintype L] [LinearOrder L]
    {B : Book M J L} {q : Params} {P : Reader W J L} {t : Tally L}

lemma IsAdditive.layers {d : M → ℝ} (h : IsAdditive d)
    {Y} {P : Layers Y L} (hp : P.Valid) : ∑ l, d (P.obj l) = d Y := by
  simpa only [hp.cut_top, h.top] using hp.sum_cut ⊤ d (h.bot _) (fun he => h he)

structure Booked (f : TFun C D) (B : Book M J L) (q : Params)
    (P : Reader W J L) (t : Tally L) : Prop extends Regime W f B q where
  fits : t.Fits q
  pages : P.Valid (wt f) B t q.H q.S

abbrev bulb (f : TFun C D) (P : Reader W J L) (ξ : J → Bool) (l : L) :=
  chip f (W.plain ((P.page ξ).obj l))

namespace Booked

open CategoryTheory.Langlands

variable (g : Booked f B q P t)
include g

lemma p_nonneg (l : L) : 0 ≤ t.p l := by
  apply nonneg_of_mul_nonneg_left _ (g.pages.pos default)
  rw [← g.pages.rank]
  exact wt_nonneg ..

lemma p_sum : ∑ l, t.p l = 1 := by
  apply mul_right_cancel₀ (g.pages.pos default).ne'
  rw [one_mul, Finset.sum_mul]
  simp only [← g.pages.rank]
  exact (activeWt_add _ _ g.exact g.good).layers (g.pages.ready _)

def stat (g : Booked f B q P t) : Stats L :=
  t.stats q (.ofFintype t.p g.p_nonneg g.p_sum)

lemma law : ⇑g.stat.law = t.p := rfl

lemma off [TensorMeasured D] : B.fixed q P.right = 0 := by
  let ξ : J → Bool := default
  let Y := W.act (P.left ξ) P.right
  have nz : wt f (P.left ξ) ≠ 0 := by
    intro e
    apply (g.pages.pos ξ).ne'
    rw [wt_iso f (W.over _ _), wt_tensor, e, zero_mul]
  have zero : B.base Y = 0 := calc
    _ = ∑ l, B.base ((P.page ξ).obj l) :=
      (g.rules.base.add.layers (g.pages.ready ξ)).symm
    _ = (∑ l, t.p l * t.μ l) * wt f (W.see Y) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [g.pages.mean, g.pages.rank, mul_comm (t.p l) (t.μ l), mul_assoc]
    _ = 0 := by rw [g.fits.center, zero_mul]
  have h : wt f (P.left ξ) * B.base P.right = 0 :=
    (g.rules.base.scale ..).symm.trans zero
  rw [Book.fixed, (mul_eq_zero.mp h).resolve_left nz, zero_div]

lemma lit (ξ : J → Bool) (l : L) :
    (bulb f P ξ l).Lamp ((bulb f P ξ l).lift ()) B q (t.v l) :=
  ⟨g.toRegime, g.pages.light ξ l, g.fits.v_nonneg l⟩

lemma works (ξ : J → Bool) (l : L) : (bulb f P ξ l).Works B q :=
  lamp_works (g.lit ξ l) ⟨l, 1, abs_one⟩

variable [TensorMeasured D] [TensorExact C] [LengthComplete D]

lemma rests (ξ : J → Bool) (l : L) :
    (bulb f P ξ l).Steady (B.resting q) q.R (g.stat.μ l) (g.stat.cost l) := by
  let s : Unit → Dial L := fun _ => ⟨l, 1, abs_one⟩
  rw [← B.rates_zero q s]
  refine (lamp_steady (g.lit ξ l) s zero_inCube (μ := g.stat.μ l) ?_).1
  rw [B.rate_zero, Book.fixed]
  change B.base ((P.page ξ).obj l) / _ = t.μ l / q.c * wt f (W.see ((P.page ξ).obj l))
  rw [g.pages.mean, div_mul_eq_mul_div]

lemma moves (ξ : J → Bool) (l : L) (s : Dial L) (hs : s.addr = l) :
    (bulb f P ξ l).Steady (B.rates q (fun _ => s) (corner ξ)) q.R
      (g.stat.μ l + g.stat.a l * s.sign) (g.stat.cost l) ∧
    (0 < len D (bulb f P ξ l).out →
      (g.stat.μ l + g.stat.a l * s.sign)^2 ≤ g.stat.cost l) := by
  refine lamp_steady (g.lit ξ l) _ (corner_inCube ξ) ?_
  let Y := (P.page ξ).obj l
  have inc : B.increment s.addr (s.sign • corner ξ) Y =
      s.sign * (t.a l * wt f (W.see Y)) := by
    simp only [Y, hs, ← g.pages.response, Book.increment, Finset.mul_sum,
      Pi.smul_apply, smul_eq_mul, mul_assoc]
  change B.rate q s (corner ξ) Y =
    (t.μ l / q.c + t.a l / q.c * s.sign) * wt f (W.see Y)
  have m : B.base Y = t.μ l * wt f (W.see Y) := g.pages.mean ..
  rw [Book.rate, Book.deg, inc, m]
  ring

lemma stats_good : g.stat.Good q := by
  refine g.fits.stats_good g.valid g.stat.law g.law ?_
  intro l hl
  let ξ : J → Bool := default
  have pos : 0 < len D (bulb f P ξ l).out := by
    change 0 < wt f (W.see ((P.page ξ).obj l))
    rw [g.pages.rank]
    exact mul_pos hl (g.pages.pos _)
  have sq (y : ℝ) (hy : |y| = 1) :
      (t.μ l + t.a l * y)^2 ≤ 2 * (q.H^2 + t.v l) := by
    have h : (t.μ l / q.c + t.a l / q.c * y)^2 ≤ q.budget (t.v l) :=
      (g.moves ξ l ⟨l,y,hy⟩ rfl).2 pos
    rw [div_mul_eq_mul_div, ← add_div, div_pow, Params.budget] at h
    exact (div_le_div_iff_of_pos_right (pow_pos g.valid.c_pos _)).mp h
  linarith only [sq 1 abs_one, sq (-1) (by simp)]

end Booked

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction
