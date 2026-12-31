module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Product.Solo.ProductDelta

/-! The image line, its normalization, restriction. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Product.Solo

open Analysis.Langlands
open scoped CompactlySupported
attribute [local instance low] InnerProductSpace.complexToReal
open CategoryTheory Sites Forms HeckeLFunctions HeckeLFunctions.Lift

variable {k : Type} [Field k] [Points k]
  {G : Ground} [ContinuousConstSMul G.Z G.Pt]
  {D : Display k} {S : Deck D G.Z}
  {U : Setup D (Div G)} {H : Harmonic G.K}
  {l : U.Leaf H} {deg : Div G →ₗ[ℝ] ℝ}
  (s : Solo G S l deg)
variable [HaveOmega k] [IsSite D]
include s

omit s in
private lemma ray {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (f : V →ₗ[ℝ] W) (d : V →ₗ[ℝ] ℝ) (ker : ∀ x, f x = 0 ↔ d x = 0)
    (y : V) (hy : d y = 1) :
    f y ≠ 0 ∧ ∀ x, f x = d x • f y := by
  refine ⟨fun h => one_ne_zero (hy.symm.trans ((ker y).mp h)), fun x => ?_⟩
  rw [← sub_eq_zero, ← map_smul, ← map_sub, ker, map_sub, map_smul, hy, smul_eq_mul,
    mul_one, sub_self]

variable (J : Subgroup G.Z)

/-- Choose a pair normalizing the discrepancy, fixed under the normalized action. -/
def tuning : invariants G H J :=
  ⟨(0, -s.unit.choose), fun z => Prod.ext (map_zero (PSquare.map (unitPull G H z.val)))
    (show translate G z.val (-s.unit.choose) = _ by
      rw [map_neg, s.unit.choose_spec.2])⟩

omit [HaveOmega k] [IsSite D] in
lemma tuning_spec : discrepancy G H deg (s.tuning J) = 1 := by
  change PSquare.trace (0 : PSquare ℝ H) - deg (-s.unit.choose) = _
  rw [map_zero, map_neg, s.unit.choose_spec.1, sub_neg_eq_add, zero_add]

/-- Generator of the image, normalized using degree and metric. -/
def starClass : s.target J := s.product J (s.tuning J)

theorem image_line : s.starClass J ≠ 0 ∧
    ∀ x, s.product J x = (PSquare.trace x.val.1 - deg x.val.2) • s.starClass J :=
  ray (s.product J) (discrepancy G H deg ∘ₗ (invariants G H J).subtype)
    (fun x => (s.kernel J x).trans sub_eq_zero.symm) _ (s.tuning_spec J)

/-- Generator before descent. -/
def starBase : H1 D.J U.ext.A := s.delta (s.tuning ⊤)

omit [HaveOmega k] in
theorem base_line : s.starBase ≠ 0 ∧
    ∀ x, s.delta x = (PSquare.trace x.1 - deg x.2) • s.starBase :=
  ray s.delta (discrepancy G H deg)
    (fun x => (s.delta_zero_iff x).trans sub_eq_zero.symm) _ (s.tuning_spec ⊤)

omit [HaveOmega k] in
theorem base_inner (x y : H) :
    s.delta (PSquare.mul ℝ x y,0) = inner ℝ x y • s.starBase := by
  simpa only [map_zero, sub_zero, PSquare.trace_mul] using s.base_line.2 (PSquare.mul ℝ x y,0)

theorem restrict_star : s.restrict J (s.starClass J) = s.starBase :=
  s.restrict_product J (s.tuning J)

variable {J} {I : Subgroup G.Z}

theorem via_star (h : I ≤ J) : s.via h (s.starClass J) = s.starClass I :=
  s.via_product h (s.tuning J)

end OAI.NumberTheory.Langlands.FundamentalCurve.Product.Solo
