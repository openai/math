module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Cell
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.StableWire
import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.SingleTheory
import OAI.NumberTheory.Langlands.FundamentalCurve.WireBasic

/-! Motion scales independent pairing. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier

open FundamentalCurve Shadow Forms CategoryTheory
open scoped Ac InnerProductSpace

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
  (W : Wires A k)

/-- Translation automorphism of wire endomorphisms scales height. -/
structure Turn [KAction W.scalar] [KTensor W.scalar] (c : ℝ)
    (t : (X : W.C) → W.End X ≃ₐ[k] W.End X) : Prop where
  pos : 0 < c
  rat {X x} : (W.meter X).rat x → (W.meter X).rat (t X x)
  height {X x} : (W.meter X).rat x →
    (W.meter X).height (t X x) = c * (W.meter X).height x
  left (X Y x) : t _ (KEnd.left _ X Y x) = KEnd.left _ X Y (t _ x)
  right (X Y y) : t _ (KEnd.right _ X Y y) = KEnd.right _ X Y (t _ y)

variable {W} [W.Laws] {P : Pool W.Live} {d : Model k P}
  {F : W.Frame d} {m : Meter k d.R}
  {R S : CommAlgCat.{0} k} {c : ℝ}
  {t : (X : W.C) → W.End X ≃ₐ[k] W.End X}
  {X Y : W.C} {ρ : R →ₐ[k] W.End X} {σ : S →ₐ[k] W.End Y}

namespace Turn

variable (h : Turn W c t)
include h

theorem rat_comp (hr : (W.meter X).Rational ρ) :
    (W.meter X).Rational ((t X).toAlgHom.comp ρ) := fun _ => h.rat (hr _)

private theorem through (X : W.C) :
    (W.meter X).Through (W.meter X) c (t X) where
  nonneg := h.pos.le
  one := map_one _
  mul _ _ := map_mul _ _ _
  rat := h.rat
  bound := ⟨0, fun _ hx => by rw [h.height hx, sub_self, abs_zero]⟩

variable [Points k] [Points.HeightAPI k]

theorem pair (p : Priced W) (s : F.WireStable m)
    (hX : 0 < W.size X) (hY : 0 < W.size Y)
    (hr : (W.meter X).Rational ρ) (hs : (W.meter Y).Rational σ) (x y) :
    (⟪F.vWire m X ((t X).toAlgHom.comp ρ) x,
      F.vWire m Y ((t Y).toAlgHom.comp σ) y⟫_ℂ).re =
      c * (⟪F.vWire m X ρ x, F.vWire m Y σ y⟫_ℂ).re := by
  have hp := p _ (by rw [W.size_tensor]; exact mul_pos hX hY)
  have := hp.regular
  have := hp.carries
  have j := product_rat W hX hY hr hs
  rw [s.inner hX hY hr hs j (Meter.left R S) (Meter.right R S) (product_left W _ _)
    (product_right W _ _)]
  rw [s.inner hX hY (h.rat_comp hr) (h.rat_comp hs) (h.rat_comp j) (Meter.left R S)
    (Meter.right R S)]
  · exact (h.through _).bil j (fun _ => rfl) _ _
  · intro a
    exact ((congrArg (t _) (product_left W ρ σ a)).trans (h.left _ _ _))
  · intro b
    exact ((congrArg (t _) (product_right W ρ σ b)).trans (h.right _ _ _))

end Turn
end OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier
