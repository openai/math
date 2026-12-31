module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Air
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Thin

/-! Nonarchimedean potential and archimedean cap. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf

open _root_.MeasureTheory ArithmeticIntersections FundamentalCurve TimeGroup LieQuotient Tiles Angular
open scoped ENNReal

open Shutter

variable {B : Base} {T : Tower B} {q : LieQuotient T.K} {c : Backdrop T}

variable {X : Shape c.sky} {a u : ℝ} (hx : Thin X a u) {h : q ≤ c.q}
  {p r : Shutter c.sky} {M : ℝ}

theorem meas_radius : MeasurableSet (radius h M) :=
  measurableSet_boxTail ..

include hx in
theorem Sep.radius_mem (hs : Sep h M p r) {x z}
    (h₁ : p.patch X x ≠ 0) (h₂ : r.patch X (x*z) ≠ 0) :
    z ∈ radius h M :=
  ⟨hx.width (patch_thick h₁) (patch_thick h₂),
    by simpa only [inv_mul_cancel_left] using hs x (patch_mem _ h₁) _ (patch_mem _ h₂)⟩

namespace Air

variable [B.Valid] [T.Valid] [HaveStabilizers] {C : ℝ} (d : Air h C)

def fuel (X : Shape c.sky) (M : ℝ) (p r : Shutter c.sky) : ℝ≥0∞ :=
  (crossing X p r).fee (d.finite.restrict (radius h M))

theorem fuel_sup (hd : Disjoint p.set r.set) :
    d.fuel X M p p + d.fuel X M r r + d.fuel X M p r ≤
      d.fuel X M (p ⊔ r) (p ⊔ r) := by
  rw [add_right_comm]
  unfold fuel
  rw [crossing_add X hd, Profile.fee_add, Profile.fee_add, Profile.fee_add]
  gcongr
  exact le_add_self

include hx

theorem fuel_le (hm : 1 ≤ M) (p r) :
    d.fuel X M p r ≤ ENNReal.ofReal (2 * C * u * a ^ 2) := by
  calc
    _ ≤ ∫⁻ _ in radius h M, ENNReal.ofReal (u * a ^ 2) ∂d.finite :=
      lintegral_mono (fun _ => ENNReal.ofReal_le_ofReal (hx.crossing_le ..))
    _ ≤ ENNReal.ofReal (u * a ^ 2) * ENNReal.ofReal C := by
      rw [setLIntegral_const]
      exact mul_le_mul_right (d.finite_bound hm) _
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul' d.nn, mul_comm _ C, ← mul_assoc]
      have := d.nn
      have := hx.up
      gcongr
      linarith

theorem fuel_eq (hs : Sep h M p r) :
    (crossing X p r).fee d.finite = d.fuel X M p r := by
  rw [fuel, Profile.fee, Profile.fee, ← lintegral_indicator meas_radius]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ radius h M
  · rw [Set.indicator_of_mem hz]
  rw [Set.indicator_of_notMem hz, show crossing X p r z = 0 from ?_, ENNReal.ofReal_zero]
  by_contra he
  obtain ⟨x,h₁,h₂⟩ := crossing_support X he
  exact hz (hs.radius_mem hx h₁ h₂)

theorem cap (hm : 1 ≤ M) (hs : Sep h M p r) (e : d.v.Eval) :
    ∃ U, Contact.Caps (p.patch X) (r.patch X) U ∧
      U.fee (d.arch e) ≤ ENNReal.ofReal (2 * C * u * a * M) := by
  let I := Set.Icc (Multiplicative.ofAdd (-1 : ℝ)) (Multiplicative.ofAdd 1)
  have hi : IsCompact (I ×ˢ (Set.univ : Set c.sky.G)) :=
    (show IsCompact I from isCompact_Icc (α := ℝ)).prod isCompact_univ
  have hc : IsCompact (closure (radius h M)) :=
    hi.of_isClosed_subset isClosed_closure
      (closure_minimal (fun _ hz => ⟨abs_le.mp hz.1, trivial⟩) hi.isClosed)
  have ha : 0 ≤ u * (a + a) := mul_nonneg hx.up (add_nonneg hx.nn hx.nn)
  use Profile.strip meas_radius hc ⟨_,ha⟩
  constructor
  · intro x z h₁ h₂
    erw [Profile.coe_strip, Set.indicator_of_mem (hs.radius_mem hx h₁.ne' h₂.ne')]
    exact mul_le_mul (hx.scale_le (patch_thick h₁.ne'))
      (add_le_add ((p.patch_le X _).trans (hx.peak _)) ((r.patch_le X _).trans (hx.peak _)))
      (add_nonneg h₁.le h₂.le) hx.up
  · erw [Profile.fee_strip]
    apply (mul_le_mul_right (d.arch_bound e hm) _).trans
    rw [show 2 * C * u * a * M = u * (a + a) * (C * M) by ring, ENNReal.ofReal_mul ha]
    erw [← ENNReal.ofReal_coe_nnreal]
    exact le_rfl

omit hx

theorem zero (X : Shape c.sky) {e : d.v.Eval}
    (he : ∀ x ∈ p.set, ∀ y ∈ r.set, ¬ (d.walk e).r x y) :
    (crossing X p r).fee (d.arch e) = 0 := by
  rw [Profile.fee, ← lintegral_zero (μ := d.arch e)]
  apply lintegral_congr_ae
  filter_upwards [d.supported e] with z hz
  rw [show crossing X p r z = 0 from ?_, ENNReal.ofReal_zero]
  by_contra hc
  obtain ⟨x,h₁,h₂⟩ := crossing_support X hc
  exact he x (patch_mem _ h₁) _ (patch_mem _ h₂) (hz x)

end Air
end OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf
