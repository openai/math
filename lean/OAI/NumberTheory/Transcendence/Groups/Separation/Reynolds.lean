module

public import OAI.NumberTheory.Transcendence.Groups.Separation.Trace
import OAI.NumberTheory.Transcendence.Groups.Affine.Null
import OAI.NumberTheory.Transcendence.Groups.Group.Coordinates
import OAI.NumberTheory.Transcendence.Groups.Representation.Basic
import OAI.NumberTheory.Transcendence.Groups.RSys.Joint
import OAI.NumberTheory.Transcendence.Groups.RSys.Rational
import OAI.NumberTheory.Transcendence.Groups.Moment

/-!
# Class tests separate in a reductive group

Distinct closed orbits can be separated by regular functions, hence by
traces with insertion of arbitrary matrices. Reductivity upgrades this
to insertions by intertwiners. Finally, rational intertwiners span all
intertwiners.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix Set

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  {G : Subgroup (GL n ℂ)}
  {K : Type} [Field K] [Algebra K ℂ]

namespace Separation

private theorem reynolds {X V : Type} [Preaffine X] [Group X]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ X V} (hr : Reductive X) (hf : CoeffRegular ρ)
    {L : V →ₗ[ℂ] ℂ} (hz : ∀ x, (∀ g, ρ g x = x) → L x = 0)
    {y : V} (hy : ∀ g, L (ρ g y) = 1) : False := by
  let s : AffineSubspace ℂ V :=
    ⟨{x | ∀ g, L (ρ g x) = 1}, by
      intro c _ _ _ hx₁ hx₂ hx₃ g
      rw [vadd_eq_add, vsub_eq_sub]
      simp [hx₁ g, hx₂ g, hx₃ g]⟩
  have hs (g) : MapsTo (ρ g) s s := by
    intro x hx h
    simpa using hx (h * g)
  obtain ⟨x, hx, hm⟩ := hr.exists_fixed_mem hf s ⟨y, hy⟩ hs
  exact zero_ne_one <| (hz x hm).symm.trans (by simpa using hx 1)

private def adj (ρ : G →* GL m ℂ) : Representation ℂ G (Matrix m m ℂ) :=
  (DistribMulAction.toModuleEnd ℂ _).comp (ConjAct.toConjAct.toMonoidHom.comp ρ)

private theorem coeffRegular_adj {ρ : G →* GL m ℂ} (h : Regular ρ) :
    CoeffRegular (adj ρ) :=
  coeffRegular_iff.mpr fun v =>
    vRegular_matrix.mpr ((h.units_val.mul (regular_const (y := v))).mul h.inv.units_val)

lemma definedOver_centralizer {X : Type} [HasSigma X] [Mul X] [TwistMul X]
    {s : Set X} (hs : DefinedOver K s) : DefinedOver K (Set.centralizer s) := by
  intro σ h _ hx y hy
  rw [← hs.image_twist h] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  rw [← twist_mul, ← twist_mul, hx z hz]

lemma span_commute (hG : DefinedOver K (G : Set (GL n ℂ)))
    {ρ : G →* GL m ℂ} (hK : RationalOn K ρ)
    {A : Matrix m m ℂ} (hA : ∀ g, Commute (ρ g).val A) :
    A ∈ Submodule.span ℂ
      {C | (∀ g, Commute (ρ g).val C) ∧ IsRationalPoint K C} := by
  let s := Units.val '' (ρ.range : Set (GL m ℂ))
  have hs : DefinedOver K s :=
    (hK.definedOver_range hG).image (fun _ _ _ => rfl)
  let U := (Subalgebra.centralizer ℂ s).toSubmodule
  have hd : DefinedOver K (U : Set (Matrix m m ℂ)) :=
    definedOver_centralizer hs
  have ha : A ∈ U := by
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    exact hA g
  rw [← hd.span_rat_matrix] at ha
  refine Submodule.span_mono ?_ ha
  rintro C ⟨hC, hr⟩
  exact ⟨fun g => hC _ ⟨_, ⟨g, rfl⟩, rfl⟩, hr⟩

private theorem adj_pairing (ρ : G →* GL m ℂ) (g x : G) (A : Matrix m m ℂ) :
    ((ρ x).val * adj ρ g A).trace = ((ρ (g⁻¹ * x * g)).val * A).trace := by
  change ((ρ x).val * ((ρ g).val * A * ((ρ g)⁻¹).val)).trace = _
  rw [← mul_assoc, trace_mul_comm, map_mul, map_mul, map_inv,
    Units.val_mul, Units.val_mul, mul_assoc, mul_assoc]

private theorem not_separated (hr : Reductive G)
    (hG : DefinedOver K (G : Set (GL n ℂ)))
    {x y : G} (h : ∀ t : ClassTest K G, t.value x = t.value y)
    {ρ : G →* GL m ℂ} (hf : Regular ρ) (hK : RationalOn K ρ)
    {A : Matrix m m ℂ}
    (hx : ∀ g, ((ρ (g * x * g⁻¹)).val * A).trace = 1)
    (hy : ∀ g, ((ρ (g * y * g⁻¹)).val * A).trace = 0) : False := by
  let tr (g : G) := (traceLinearMap m ℂ ℂ).comp (LinearMap.mulLeft ℂ (ρ g).val)
  refine reynolds hr (coeffRegular_adj hf) (L := tr x - tr y) (y := A) ?_ ?_
  · intro z hz
    change z ∈ LinearMap.ker (tr x - tr y)
    refine (Submodule.span_le.mpr ?_)
      (span_commute hG hK (A := z) fun g => (Units.mul_inv_eq_iff_eq_mul _).mp (hz g))
    rintro C ⟨hC, rC⟩
    exact sub_eq_zero.mpr (h ⟨.of m, ρ, C, hC, hf, hK, rC⟩)
  · intro g
    simp only [tr, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.mulLeft_apply, traceLinearMap_apply, adj_pairing]
    specialize hx g⁻¹
    specialize hy g⁻¹
    rw [inv_inv] at hx hy
    rw [hx, hy, sub_zero]

lemma trace_expression {f : GL n ℂ → ℂ} (hf : Regular f) :
    ∃ (e : TensorExpr) (A : Matrix (e.idx n) (e.idx n) ℂ),
      ∀ z, ((e.eval z).val * A).trace = f z := by
  obtain ⟨p, hp⟩ := regular_GL_iff.mp hf
  obtain ⟨e, u, v, he⟩ := exists_coeff_poly.{0, 0} p
  refine ⟨e, vecMulVec u v, fun z => ?_⟩
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm, ← hp, he ℂ z]
  rfl

/-- Class tests separate pairs with non-conjugate semisimple parts, in a
reductive group. -/
theorem ssConj_of_classTest_reductive [StructureTheory]
    (hz : ZClosed (G : Set (GL n ℂ))) (hr : Reductive G)
    (hG : DefinedOver K (G : Set (GL n ℂ)))
    {x y : G} (h : ∀ t : ClassTest K G, t.value x = t.value y) :
    SSConj G x.val y.val := by
  let s (g : G) : G := ⟨_, hz.theory.ssPart_mem g.property⟩
  have he (t) : ClassTest.value (K := K) t (s x) = t.value (s y) := by
    rw [show t.value (s x) = _ from t.value_ssPart hz x,
      show t.value (s y) = _ from t.value_ssPart hz y]
    exact h t
  have hc (g : G) := hz.theory.orbit_closed (s g).property (isSS_ssPart g.val)
  by_contra hxy
  obtain ⟨f, hf, hy, hx⟩ := (hc y).exists_regular_separating (hc x) (by
    rw [Set.disjoint_left]
    rintro _ ⟨g, hg, rfl⟩ ⟨k, hk, heq⟩
    refine hxy ⟨_, G.mul_mem (G.inv_mem hg) hk, ?_⟩
    beta_reduce at heq
    change g⁻¹ * k * (s x).val * _ = (s y).val
    rw [_root_.mul_inv_rev, mul_assoc g⁻¹, ← mul_assoc, mul_assoc g⁻¹, heq]
    simp [mul_assoc])
  obtain ⟨e, A, hA⟩ := trace_expression hf
  refine not_separated hr hG he (ρ := e.eval.comp G.subtype)
    (e.regular_eval.comp regular_subtype_val)
    (fun σ _ g _ _ => e.twist_eval σ g) (A := A) ?_ ?_
  · intro g
    exact (hA _).trans (hx _ ⟨g.val, g.property, rfl⟩)
  · intro g
    exact (hA _).trans (hy _ ⟨g.val, g.property, rfl⟩)

end Separation
end OAI.NumberTheory.Transcendence.Groups
