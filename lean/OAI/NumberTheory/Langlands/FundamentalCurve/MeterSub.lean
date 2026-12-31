module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MeterBasic

/-! # Pullback of meters -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

variable {k L L' : Type} [Field k]
    [Ring L] [Algebra k L] [Ring L'] [Algebra k L']
variable {m : Meter k L} {m' : Meter k L'}

/-- Postcompose a reading. -/
def Reading.post {B : Type} [CommRing B] [Algebra k B] (r : Reading k L B) (f : L →ₐ[k] L') :
    Reading k L' B where
  weight := r.weight
  eval n := f.comp (r.eval n)

namespace Meter

/-- Embedding of meters (need not be injective). -/
structure Embeds (m : Meter k L) (m' : Meter k L') (f : L →ₐ[k] L') : Prop where
  unit {x} : IsUnit (f x) → IsUnit x
  rat {x} : m'.rat (f x) ↔ m.rat x
  height {x} : m.rat x → m'.height (f x) = m.height x

variable {f : L →ₐ[k] L'}

lemma Embeds.regular (h : m.Embeds m' f) [hm : m'.Regular] : m.Regular where
  uncountable := hm.uncountable
  rat_mul hx hy := h.rat.mp (by rw [map_mul]; exact hm.rat_mul (h.rat.mpr hx) (h.rat.mpr hy))
  rat_inv x hx := h.rat.mp <| hm.rat_inv (Units.map f.toMonoidHom x) (h.rat.mpr hx)
  height_nonneg hx := by rw [← h.height hx]; exact hm.height_nonneg (h.rat.mpr hx)
  height_mul {x y} hx hy := by
    have hxy : m.rat (x * y) :=
      h.rat.mp (by rw [map_mul]; exact hm.rat_mul (h.rat.mpr hx) (h.rat.mpr hy))
    rw [← h.height hxy, ← h.height hx, ← h.height hy, map_mul]
    exact hm.height_mul (h.rat.mpr hx) (h.rat.mpr hy)
  height_inv x hx := by
    have h' : m.rat ((x⁻¹ : Lˣ) : L) :=
      h.rat.mp <| hm.rat_inv (Units.map f.toMonoidHom x) (h.rat.mpr hx)
    rw [← h.height h', ← h.height hx]
    exact hm.height_inv (Units.map f.toMonoidHom x) (h.rat.mpr hx)
  primitive g hg n u hu :=
    (hm.primitive (f.comp g) (fun b => h.rat.mpr (hg b)) n u hu).mono
      (fun _ he he' => he (h.unit he'))

end Meter

variable {B : Type} [CommRing B] [Algebra k B] {f : L →ₐ[k] L'} {r : Reading k L B}
variable {fee : L → ℝ} {fee' : L' → ℝ}

lemma Reading.OK.post (hr : r.OK m) (h : m.Embeds m' f) : (r.post f).OK m' where
  pos := hr.pos
  rat n x := h.rat.mpr (hr.rat n x)
  bound x := (hr.bound x).imp fun _ hc n => (h.height (hr.rat n x)).le.trans (hc n)

lemma Reading.OK.prices_post (hr : r.OK m)
    (hf : ∀ x, m.rat x → fee' (f x) = fee x) (a) :
    (r.post f).Prices fee' a ↔ r.Prices fee a := by
  have hc : (r.post f).cost fee' = r.cost fee := by
    funext x
    exact congrArg ultralim (funext fun n =>
      congrArg (· / r.weight n) (hf _ (hr.rat n x)))
  unfold Prices dyadic
  rw [hc]

lemma Meter.Embeds.carries [m.Regular] [hc : m'.Carries fee']
    (h : m.Embeds m' f)
    (hf : ∀ x, m.rat x → fee' (f x) = fee x) : m.Carries fee where
  nonneg hx := by rw [← hf _ hx]; exact hc.nonneg (h.rat.mpr hx)
  le hx := by rw [← hf _ hx, ← h.height hx]; exact hc.le (h.rat.mpr hx)
  mul hx hy := by
    rw [← hf _ hx, ← hf _ hy, ← hf _ (Regular.rat_mul hx hy), map_mul]
    exact hc.mul (h.rat.mpr hx) (h.rat.mpr hy)
  exists_price r hr := (hc.exists_price _ (hr.post h)).imp fun a => (hr.prices_post hf a).mp

end OAI.NumberTheory.Langlands.FundamentalCurve
