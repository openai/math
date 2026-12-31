module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Fission

/-!
# Pairing clean sales

`Cement` is an interface for width gap arithmetic at FG rectangles.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo

open CategoryTheory.Langlands
open Filter _root_.Topology Almanac

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {g : Foundry B S} {s : g.Shop}
  [GenericKit.{0}] {o : Outpost B}

/-- Rectangle estimate (assuming `Cement`). -/
structure Cement (S : FieldSetup F) (o : Outpost B) : Prop where
  rank (p : Shipment) (h : p.Sound) x y : rk (p.actual S o x y) = rk x * rk y
  spoil (p : Shipment) (h : p.Sound) {W : ℝ} (pos : 0 < W) x y u v :
    gap (genRed W (p.actual S o x y)) (genRed W (p.actual S o u v)) ≤
      rk y * gap (genRed W x) (genRed W u) + rk x * gap (genRed W y) (genRed W v)

namespace Sight

variable (z x y : Sight s o.sys)

abbrev split : Shipment := ⟨x.w,y.w,z.w⟩
abbrev combo : x.cut → y.cut → z.cut := (z.split x y).actual S o

structure Linked : Prop where
  sound : (z.split x y).Sound
  basis : z.combo x y x.basis y.basis ≤ z.basis

variable {z x y}

lemma Linked.spoil (h : z.Linked x y) (c : Cement S o) {W} (hw : 0 < W) (a b) :
    z.spoil W (z.combo x y a b) ≤ rk b * x.spoil W a + rk a * y.spoil W b := by
  unfold Sight.spoil
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hw.le
  exact (gap_anti_right (genRed_mono W h.basis) _).trans (c.spoil _ h.sound hw ..)

end Sight

namespace Actual

variable {I : Type} (z x y : Actual s o I)

abbrev combo (a : x.Cut) (b : y.Cut) : z.Cut :=
  fun i => (z i).combo (x i) (y i) (a i) (b i)

variable {z x y} {a : x.Cut} {b : y.Cut} {U : UFrame I} {W fee fx fy : I → ℝ}

lemma Clean.combo (hx : x.Clean U W fx a) (hy : y.Clean U W fy b) (c : Cement S o)
    (link : ∀ᶠ i in U.f, (z i).Linked (x i) (y i)) (pos : ∀ᶠ i in U.f, 0 < W i)
    (pay : ∀ᶠ i in U.f, 0 ≤ fee i) (scale : ∀ᶠ i in U.f, fee i = fx i * fy i) :
    z.Clean U W fee (z.combo x y a b) := by
  obtain ⟨_,p⟩ := hx.price
  obtain ⟨_,q⟩ := hy.price
  refine ⟨⟨_, (p.mul q).congr' ?_⟩,?_⟩
  · filter_upwards [link,scale] with i l e
    unfold Actual.combo Sight.combo
    rw [e,c.rank _ l.sound,div_mul_div_comm]
  · have e := (q.mul hx.tidy).add (p.mul hy.tidy)
    rw [mul_zero,mul_zero,zero_add] at e
    refine squeeze_zero' ?_ ?_ e
    · filter_upwards [pay,pos] with i p k
      exact div_nonneg (div_nonneg (gap_nonneg ..) k.le) p
    filter_upwards [link,scale,pay,pos] with i l e p k
    rw [div_mul_div_comm, div_mul_div_comm, mul_comm (fy i), ← e, ← add_div]
    exact div_le_div_of_nonneg_right (l.spoil c k ..) p

end Actual

end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
