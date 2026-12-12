module

public import OAI.NumberTheory.Vojta.Unbounded.Truncated.PointField
public import OAI.NumberTheory.Vojta.Unbounded.Transfer.JacobianInequalities
import OAI.NumberTheory.Vojta.Unbounded.Truncated.CountExtension
import OAI.NumberTheory.Vojta.Unbounded.Truncated.NormalCrossings
import OAI.NumberTheory.Vojta.Geometry.Height.HeightAndCounting
import OAI.NumberTheory.Vojta.Geometry.AlgebraicPoint.TruncatedBoundOfClosedPoints
import OAI.NumberTheory.Vojta.Comparison.WeilHeight
import OAI.NumberTheory.Vojta.Comparison.Variety
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Discrepancy
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.LocalFormula

/-!
# Theorem A from the relative Jacobian bound
-/

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta.Comparison OAI.NumberTheory.Vojta.Geometry

namespace OAI.NumberTheory.Vojta.Unbounded

open Truncated

section
variable {K : Type} [Field K] [NumberField K]
  {X : Scheme.{0}} {π : X ⟶ Sp K} [IsIntegral X]

/-- Closed-point bound. Pass from FK(P) to the given evaluation field. -/
private theorem closed_bound {M : ReductionModel π} {D : Set X} (hD : IsClosed D)
    {hL hA : X → ℝ} {r : ℕ} {ε : ℝ}
    (h : Bound M D hL hA r ε) :
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ D ⊆ Z ∧
      ∀ u : ℝ, 0 < u → ∃ c : ℝ,
      ∀ (F : Type) [Field F] [NumberField F]
        {E : Type} [Field E] [NumberField E] [Algebra F E] (x : X.pt E),
        x.support ∉ Z → Module.finrank F (pointField F x.hom) ≤ r →
        hL x.support ≤ M.count D x + charge F E + ε * hA x.support + c * cost u F := by
  obtain ⟨U, hU, hU', ineq⟩ := h
  refine ⟨(U : Set X)ᶜ, U.isOpen.isClosed_compl,
    Set.nonempty_compl.mp ⟨_, not_not.mpr hU⟩, (fun _ hz hu => hU' hu hz), ?_⟩
  intro u hu
  obtain ⟨c, hc⟩ := ineq u hu
  refine ⟨c, ?_⟩
  intro F _ _ E _ _ _ x hx hd
  obtain ⟨y, hy⟩ := (pointField_le_iff F x _).mp le_rfl
  have e : y.support = x.support := (y.support_map _).symm.trans (congrArg Scheme.pt.support hy)
  have hy' : y.support ∈ U := e.symm ▸ not_not.mp hx
  have b := hc F y hy' hd
  have loss := count_add_charge_le M countSpec F E hD y (hU' hy')
  rw [hy] at loss
  rw [e, add_comm (charge ..)] at b
  exact b.trans (add_le_add_left (add_le_add_left loss _) _)

private theorem near [IsProper π] {M : X.Modules} {L : X.Line} (hm : Represents L M)
    {f : OAI.NumberTheory.Vojta.AlgPt π → ℝ} {g : X → ℝ}
    (hf : OAI.NumberTheory.Vojta.Weil M f) (hg : IsWeil L g) :
    ∃ c : ℝ, ∀ x, |f x - g (OAI.NumberTheory.Vojta.supp x.val)| ≤ c := by
  obtain ⟨c, hc⟩ := (WeilProof.lift hg).mp (hm.weil.mp hf)
  exact ⟨c, fun x => hc (points x)⟩

end

private lemma absorb {k a k' a' dk da ε c t B : ℝ}
    (h : k ≤ t + ε * a + c * B)
    (hk : |k' - k| ≤ dk) (ha : |a' - a| ≤ da)
    (hε : 0 < ε) (hB : 1 ≤ B) :
    k' ≤ t + ε * a' + (c + |dk + ε * da|) * B := by
  linarith [(abs_le.mp hk).2, mul_le_mul_of_nonneg_left (abs_le.mp ha).1 hε.le,
    Truncated.add_le_mul hB c (dk + ε * da)]

public theorem truncatedHeight_of_relativeJacobian (jt : RelativeJacobianBound) : RelativeTruncatedHeightInequality := by
  intro K _ _ X π _ _ _ D hD A hA b M r _ ε hε
  obtain ⟨L, hL⟩ := isLine_iff_exists_representation.mp hA
  have nc := ((normalCrossings_iff π D).mp hD).1
  obtain ⟨k, hk⟩ := heightSpec.exists_height π (logCanonical π D.support)
  obtain ⟨a, ha⟩ := heightSpec.exists_height π L
  obtain ⟨Z, cl, ne, sub, bound⟩ := closed_bound nc.isClosed
    (bound_nc heightSpec countSpec canonicalSpec chartGeneratorThm jt nc
      (model M) ((hL.big_iff π).mp b) hk ha r hε)
  refine ⟨Z, cl, ne, sub, fun f g hf hg u hu => ?_⟩
  obtain ⟨dk, hdk⟩ := near (represents_logCanonicalBundle π hD) hf hk
  obtain ⟨da, hda⟩ := near hL hg ha
  obtain ⟨c, hc⟩ := bound u hu
  refine ⟨c + |dk + ε * da|, ?_⟩
  intro F E _ _ _ _ _ _ P σ x hx hP hd
  rw [count_eq]
  refine absorb ?_ (hdk x) (hda x) hε (one_le_cost _ hu.le)
  rw [support_lift hx]
  exact hc F (schemePoint P) hP hd

end OAI.NumberTheory.Vojta.Unbounded
