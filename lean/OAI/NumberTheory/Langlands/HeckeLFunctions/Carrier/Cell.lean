module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Enlarge
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Wire
public import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.Joint
import OAI.NumberTheory.Langlands.FundamentalCurve.WireBasic

/-! Wire carriers. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier

open FundamentalCurve CategoryTheory
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k]

/-- A wire carrier on X, already inverse-enlarged. -/
structure Cell (W : Wires A k) [KAction W.scalar] (X : W.C) where
  pos : 0 < W.size X
  R : CommAlgCat.{0} k
  act : R →ₐ[k] W.End X
  full : Full act
  rat : (W.meter X).Rational act

/-- All wire carriers. -/
abbrev Cells (W : Wires A k) [KAction W.scalar] := (X : W.C) × Cell W X

def Priced (W : Wires A k) [KAction W.scalar] : Prop :=
  ∀ X, 0 < W.size X → (W.meter X).Priced

variable (W : Wires A k) {X Y : W.C} {R S : CommAlgCat.{0} k}

variable [KAction W.scalar] in
theorem cell (p : Priced W) (hX : 0 < W.size X) {ρ : R →ₐ[k] W.End X}
    (hr : (W.meter X).Rational ρ) :
    ∃ (a : Cell W X) (f : R ⟶ a.R), Envelope ρ a.act f := by
  have := (p X hX).regular
  obtain ⟨_,_,f,e,h⟩ := enlarge hr
  exact ⟨⟨hX,_,_,e.toFull,h⟩, f, e⟩

variable {W} [KAction W.scalar] in
theorem Cell.many (a : Cell W X) (p : Priced W) : Trop.ManyUnits k a.R := by
  have := (p X a.pos).regular
  exact a.full.many a.rat

section
variable [KAction W.scalar] [KTensor W.scalar]

def product (ρ : R →ₐ[k] W.End X) (σ : S →ₐ[k] W.End Y) :
    Meter.pairRing R S →ₐ[k] W.End (X ⊗ₒ Y) :=
  Meter.joint ((KEnd.left _ X Y).comp ρ) ((KEnd.right _ X Y).comp σ)
    (fun _ _ => KEnd.commute _ _)

theorem product_left (ρ : R →ₐ[k] W.End X) (σ : S →ₐ[k] W.End Y) (x) :
    product W ρ σ (Meter.left R S x) = KEnd.left _ X Y (ρ x) := Meter.joint_left ..

theorem product_right (ρ : R →ₐ[k] W.End X) (σ : S →ₐ[k] W.End Y) (y) :
    product W ρ σ (Meter.right R S y) = KEnd.right _ X Y (σ y) := Meter.joint_right ..

/-- On box wire take inverse enlargement of joint image. -/
abbrev Combines (a : Cell W X) (b : Cell W Y) (c : Cell W (X ⊗ₒ Y))
    (f : Meter.pairRing a.R b.R ⟶ c.R) : Prop :=
  Envelope (product W a.act b.act) c.act f

end

variable [W.Laws]

theorem height_left {x : W.End X} (hx : (W.meter X).rat x) (hY : 0 < W.size Y) :
    (W.meter _).height (KEnd.left _ X Y x) = (W.meter _).height x := by
  rw [W.meter_height, W.meter_height, KEnd.hom_left, W.size_tensor,
    (W.whisker Y hY).height ((W.meter_rat x).mp hx), mul_div_mul_right _ _ hY.ne']

theorem height_right {y : W.End Y} (hy : (W.meter Y).rat y) (hX : 0 < W.size X) :
    (W.meter _).height (KEnd.right _ X Y y) = (W.meter _).height y := by
  rw [W.meter_height, W.meter_height, KEnd.hom_right, W.size_tensor,
    (W.whiskerL X hX).height ((W.meter_rat y).mp hy),
    mul_comm (W.size X), mul_div_mul_right _ _ hX.ne']

theorem product_rat {ρ : R →ₐ[k] W.End X} {σ : S →ₐ[k] W.End Y}
    (hX : 0 < W.size X) (hY : 0 < W.size Y)
    (hr : (W.meter X).Rational ρ) (hs : (W.meter Y).Rational σ) :
    (W.meter _).Rational (product W ρ σ) := by
  intro z
  induction z using TensorProduct.inductionOn with
  | add _ _ ih jh => rw [map_add]; exact W.score.rat_add ih jh
  | tmul x y =>
    erw [product, Meter.joint, Algebra.TensorProduct.lift_tmul]
    exact W.seq.rat ((W.whiskerL X hX).rat_iff.mpr (hs y)) ((W.whisker Y hY).rat_iff.mpr (hr x))

theorem combines (p : Priced W) (a : Cell W X) (b : Cell W Y) :
    ∃ c f, Combines W a b c f :=
  cell W p (by rw [W.size_tensor]; exact mul_pos a.pos b.pos)
    (product_rat W a.pos b.pos a.rat b.rat)


end OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier
