module

public import OAI.NumberTheory.Langlands.WireSys.HorizontalHeight
public import OAI.NumberTheory.Langlands.Similarity
import OAI.NumberTheory.Langlands.ED.WidthReal
import OAI.NumberTheory.Langlands.ED.Scalar.Efficiency

/-!
# Intrinsic height space of a horizontal resolution

Assume coherence of the ambient arithmetic. Closed span of vectors
from the horizontal category realizes its height space in the sense
of pairing and density. No need to assume separate coherence of the
resolution's arithmetic.
-/

public section

namespace OAI.NumberTheory.Langlands.WireSys.Sub

open ArithmeticIntersections ED
open scoped InnerProductSpace Ac

variable {R : Arith} [R.NeutralTensor] (U : R.wires.Sub)
variable {s : Scalar R} (hs : s.Valid) (close : Bool)

include hs

theorem scalar_valid : (U.scalar s close).Valid where
  add a b := (congrArg (U.horiz close).F.mapUnit (hs.add a b)).trans
    ((U.horiz close).F.mapUnit_add (s a) (s b))
  mul a b := (congrArg (U.horiz close).F.mapUnit (hs.mul a b)).trans
    ((U.horiz close).F.mapUnit_seq (s a) (s b))
  one := (congrArg (U.horiz close).F.mapUnit hs.one).trans (U.horiz close).F.mapUnit_aid

theorem realize_similarity :
    (U.scalar s close).Similarity s (U.horiz close).realize.bundleT 1 := by
  apply (U.horiz close).realize.heightSimilarity (U.scalar_valid hs close) hs
  intro a
  refine ((U.horiz close).realize.mapUnit_base (s a)).trans ?_
  change aid _ ≫ₐ s a ≫ₐ aid _ = s a
  simp

variable [Division] [Division.Laws] [PencilExtension.{0}] [R.Coherent]
variable {d e : Type} [Fintype d] [Fintype e]

variable {close}

local notation "τ" => U.scalar s close
local notation "V" => U.hvec s close
local notation "r" => U.realize_similarity hs close

variable {A : Diagram d (U.horiz close).R.B} {C : Diagram e (U.horiz close).R.B}
variable {X : Diagram (d ⊕ e) (U.horiz close).R.B}

theorem inner_hvec (ha : (τ).Horizontal A) (hc : (τ).Horizontal C)
    (x : d → ℂ) (y : e → ℂ) :
    ⟪V C y, V A x⟫_ℂ = (τ).pair A C x y := by
  change ⟪(V C y).val, (V A x).val⟫_ℂ = _
  rw [U.coe_hvec s close hc, U.coe_hvec s close ha]
  refine (hs.inner_vec ((r).horiz ha) ((r).horiz hc) x y).trans ?_
  rw [(r).pair_post ha hc, Complex.ofReal_one, one_mul]

theorem hvec_left (ha : (τ).Horizontal A) (hc : (τ).Horizontal C)
    (hx : (τ).Product A C X) (x : d → ℂ) : V X (leftRow x) = V A x := by
  apply Subtype.ext
  rw [U.coe_hvec s close (ha.product hc hx), U.coe_hvec s close ha]
  exact ((r).horiz ha).vec_left hs ((r).horiz hc) ((r).product hx) x

theorem hvec_right (ha : (τ).Horizontal A) (hc : (τ).Horizontal C)
    (hx : (τ).Product A C X) (y : e → ℂ) : V X (rightRow y) = V C y := by
  apply Subtype.ext
  rw [U.coe_hvec s close (ha.product hc hx), U.coe_hvec s close hc]
  exact ((r).horiz ha).vec_right hs ((r).horiz hc) ((r).product hx) y

theorem hvec_subst (ha : (τ).Horizontal A) (L : Matrix e d GaussRat) (x : e → ℂ) :
    V (A.subst L) x = V A (rowAct L x) := by
  apply Subtype.ext
  rw [U.coe_hvec s close (ha.subst (r).src L), U.coe_hvec s close ha]
  exact ((r).horiz ha).vec_subst hs L x

theorem hvec_row (ha : (τ).Horizontal A) (x : d → GaussRat) :
    V (A.subst (row x)) 1 = V A (GaussRat.toComplex ∘ x) := by
  rw [U.hvec_subst hs ha, rowAct_row]

theorem norm_sq_hvec_le (ha : (τ).Horizontal A) (x : d → ℂ) :
    ‖V A x‖ ^ 2 ≤ (gram A x x).re := by
  change ‖(V A x).val‖ ^ 2 ≤ _
  rw [U.coe_hvec s close ha]
  refine (((r).horiz ha).norm_sq_le hs x).trans ?_
  rw [(r).gram_post ha, Complex.ofReal_one, one_mul]

theorem pair_eq_norm_sq (ha : (τ).Horizontal A) (x : d → ℂ) :
    (τ).pair A A x x = (‖V A x‖ ^ 2 : ℝ) := by
  rw [← U.inner_hvec hs ha ha, inner_self_eq_norm_sq_to_K]
  push_cast; rfl

variable (close)

theorem dense_hvec :
    Dense {v | ∃ A : Diagram Unit (U.horiz close).R.B, (τ).Horizontal A ∧ v = V A 1} := by
  intro v
  let D := {v | ∃ A : Diagram Unit (U.horiz close).R.B, (τ).Horizontal A ∧ v = V A 1}
  let S := { u | ∃ (d : Type) (_ : Fintype d)
      (A : Diagram d (U.horiz close).R.B) (x : d → ℂ), (τ).Horizontal A ∧ (V A x).val = u }
  suffices v.val ∈ Subtype.val '' closure D by
    obtain ⟨w,hw,e⟩ := this
    exact (Subtype.ext e : w = v) ▸ hw
  refine closure_minimal ?_
    ((U.isClosed_height s close).isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_closure)
    v.property
  apply Set.Subset.trans (b := S)
  · intro u hu
    induction hu using Submodule.span_induction with
    | mem u h =>
      obtain ⟨_,_,A,x,ha,rfl⟩ := h
      exact ⟨_,_,A,x,ha,U.coe_hvec s close ha x⟩
    | zero =>
      obtain ⟨A,ha⟩ := (r).src.exists_horizontal Unit
      exact ⟨_,_,A,0,ha,by rw [map_zero]; rfl⟩
    | add _ _ _ _ ia ib =>
      obtain ⟨_,_,A,x,ha,rfl⟩ := ia
      obtain ⟨_,_,C,y,hc,rfl⟩ := ib
      have hx := ha.product_cross (r).src hc
      refine ⟨_,_,_,leftRow x + rightRow y,ha.product hc hx,?_⟩
      rw [map_add, U.hvec_left hs ha hc hx, U.hvec_right hs ha hc hx]
      rfl
    | smul c _ _ ia =>
      obtain ⟨_,_,A,x,ha,rfl⟩ := ia
      exact ⟨_,_,A,c • x,ha,by rw [map_smul]; rfl⟩
  · rintro _ ⟨_,_,A,x,ha,rfl⟩
    refine ⟨_, ?_, rfl⟩
    exact GaussRat.denseRange_row.induction_on x
      (isClosed_closure.preimage (V A).continuous_of_finiteDimensional)
      (fun y => subset_closure ⟨_,ha.subst (r).src (row y), (U.hvec_row hs ha y).symm⟩)

theorem isHeight :
    (τ).IsHeight { H := U.height s close, vec := fun A => V A } where
  inner_vec ha hc x y := U.inner_hvec hs ha hc x y
  dense := U.dense_hvec hs close

theorem hvec_iso {A B : Diagram d (U.horiz close).R.B} (ha : (τ).Horizontal A)
    (hb : (τ).Horizontal B) (i : A.IsoOn B Set.univ) (x : d → ℂ) :
    V A x = V B x := by
  apply Subtype.ext
  rw [U.coe_hvec s close ha, U.coe_hvec s close hb]
  simpa using! ((r).horiz ha).vec_compare hs ((r).horiz hb) (i.post _).compare x

attribute [local instance] InnerProductSpace.complexToReal

theorem efficient_hvec (v : U.height s close) {ε : ℝ} (he : 0 < ε) :
    ∃ A : Diagram Unit (U.horiz close).R.B, (τ).Horizontal A ∧
      (gram A 1 1).re + ‖v‖ ^ 2 - 2 * ⟪v, V A 1⟫_ℝ < ε :=
  (U.isHeight hs close).efficient (U.scalar_valid hs close) v he

end OAI.NumberTheory.Langlands.WireSys.Sub
