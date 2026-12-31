module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightFacts
public import OAI.NumberTheory.Langlands.HeightActionAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.HeightFacts.PairRe

/-!
# Packaging height facts
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.HeightFacts

open ArithmeticIntersections Arith ED
open scoped InnerProductSpace

variable [Division] [Division.Laws] [PencilExtension.{0}]
  {R : Arith} {s : Scalar R} {d e : Type} [Fintype d] [Fintype e]

local notation "j" => GaussRat.toComplex

variable [R.NeutralTensor]

section

variable [R.Coherent] (U : R.wires.Sub) (hs : s.Valid) (c : Bool)
local notation "v" => U.hvec s c
local notation "t" => U.scalar s c
include hs

private theorem pairing {A : Diag U c d} {B : Diag U c e} {X}
    (ha : (t).Horizontal A) (hb : (t).Horizontal B) (hx : Product t A B X) (x y) :
    (⟪v A (j ∘ x), v B (j ∘ y)⟫_ℂ).re =
      (q X (Sum.elim x y) - q A x - q B y) / 2 := by
  rw [← inner_conj_symm, Complex.conj_re, U.inner_hvec hs ha hb]
  exact pair_re (U.scalar_valid hs c) ha hb hx x y

public theorem hilbert : Hilbert U s c where
  scalar := U.scalar_valid hs c
  effective := (U.scalar_valid hs c).effective
  product := product_exists (U.scalar_valid hs c)
  iso := U.hvec_iso hs c
  pairing := pairing U hs c
  dense := U.dense_hvec hs c
  defect {d} _ {A X} ha hx x := by
    have h := pairing U hs c ha ha hx x (-x)
    have he : q A (-x) = q A x := by rw [q, q, Width.sq_neg]
    have hj : j ∘ (-x) = -(j ∘ x) := by funext i; exact map_neg j (x i)
    rw [hj, map_neg, inner_neg_right, Complex.neg_re, inner_self_eq_norm_sq_to_K, he] at h
    norm_cast at h
    change -(‖v A (j ∘ x)‖ ^ 2) = _ at h
    linarith

end

public theorem holds [HeightAPI] [Resolutions] [BasedLifts] [BasedUniqueAPI] [BasedTestAPI]
    {G : Type} [Group G] [TopologicalSpace G]
    {D : R.wires.SubRightAct (TimeGroup G)} {c : Bool}
    (h : D.HeightSetup s c) : Holds D s c := by
  let := h.coherent
  have hf := D.sub.horiz_valid c h.form
  exact ⟨hilbert _ h.scalar c, hf, h.scales.translate hf, h.horizontal, (HeightAPI.law h).action⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.HeightFacts
