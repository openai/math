module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Product.ProductCoeff
public import OAI.NumberTheory.Langlands.HarmonicCoeff
public import OAI.NumberTheory.Langlands.HilbRep.Representation

/-! Orbifold coefficients, both versions of FC unary quotient. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Product.Solo
open CategoryTheory Sites Forms HeckeLFunctions HeckeLFunctions.Lift TimeGroup
open scoped _root_.TensorProduct

variable {k : Type} [Field k] [Points k]
  {G : Ground} [ContinuousConstSMul G.Z G.Pt]
  {D : Display k} {S : Deck D G.Z}
  {U : Setup D (Div G)} {H : Harmonic G.K}
  {l : U.Leaf H} {deg : Div G →ₗ[ℝ] ℝ}
  (s : Solo G S l deg)
  (B : OpenSubgroup G.K) (E : HilbRep (TimeGroup B))


/-- Field-subgroup deck action, on raw forms. -/
abbrev raw := s.formsAction.via (incl B).toMonoidHom

/-- Forms tensored with the coefficient via deck descent. -/
abbrev orbForms := (S.pre (incl B).toMonoidHom).withRep E.rep (s.raw B).pre

variable [FiniteDimensional ℂ E]

theorem orbForms_sheaf [IsSite D] [HaveOmega k] :
    Presheaf.IsSheaf (S.pre (incl B).toMonoidHom).quot.J (s.orbForms B E) :=
  (s.raw B).rep_isSheaf _ s.forms_isSheaf

variable (H)

abbrev returnForm (z : TimeGroup B) : H →ₗ[ℂ] H := ((H.grade 1).ρ (incl B z⁻¹)).toLinearMap

omit [ContinuousConstSMul G.Z G.Pt] in
theorem fixed : (H.coeff 1 B E).orbifold =
    Deck.fixed (fun z => TensorProduct.map (returnForm H B z) (E.rep z⁻¹)) := by
  ext v
  rw [HilbRep.mem_orbifold]
  refine Iff.trans (Equiv.inv (TimeGroup B)).forall_congr_left ?_
  refine forall_congr' fun z => ?_
  rw [H.coeff_ρ, TensorProduct.mapL_apply]
  rfl

variable {H}

lemma raw_pull (z v) :
    (s.raw B).pull z (s.forms v) = s.forms (returnForm H B z v) := by
  rw [raw, Deck.Down.via_pull, s.pull_forms, returnForm, map_inv, H.grade_one_pull]
  rfl

/-- Eigenforms `fc:rec:orb`, `fc:over:eigen`: the field-curve exponent
space (in tensor coordinates) is section space on the orbifold. -/
def eigen (p : ℂ) :
    (H.coeff 1 B E).subexp p ≃ₗ[ℂ] Γₘ (s.orbForms B (E.timeTwist p)) :=
  (LinearEquiv.ofEq _ _ ((H.exponent_eq_orbifold 1 B E p).trans
    (fixed H B (E.timeTwist p)))).trans
    ((s.raw B).repDown _ s.forms _ (s.raw_pull B))

theorem eigen_app (p x X) :
    (s.eigen B E p x).app ((S.pre (incl B).toMonoidHom).incl.obj X) =
      TensorProduct.map (Γₘ.eval X ∘ₗ l.forms) LinearMap.id x.val := by
  rw [eigen, LinearEquiv.trans_apply, Deck.Down.repDown_app]
  rfl

/-- All sections on the orbifold quotient, in the flow notation. -/
def orbSections :
    (H.coeff 1 B E).orbifold ≃ₗ[ℂ] Γₘ (s.orbForms B E) :=
  (LinearEquiv.ofEq _ _ (fixed H B E)).trans
    ((s.raw B).repDown _ s.forms _ (s.raw_pull B))

theorem orbSections_app (x X) :
    (s.orbSections B E x).app ((S.pre (incl B).toMonoidHom).incl.obj X) =
      TensorProduct.map (Γₘ.eval X ∘ₗ l.forms) LinearMap.id x.val := by
  rw [orbSections, LinearEquiv.trans_apply, Deck.Down.repDown_app]
  rfl

abbrev rest : B →* TimeGroup B := MonoidHom.inr _ _
abbrev coast := (incl B).toMonoidHom.comp (rest B)
abbrev shore := s.formsAction.via (coast B)

/-- Forms tensored with the coefficient on the field curve. -/
abbrev fieldForms := (S.pre (coast B)).withRep (E.rep.comp (rest B)) (s.shore B).pre

theorem fieldForms_sheaf [IsSite D] [HaveOmega k] :
    Presheaf.IsSheaf (S.pre (coast B)).quot.J (s.fieldForms B E) :=
  (s.shore B).rep_isSheaf _ s.forms_isSheaf

lemma shore_pull (z v) :
    (s.shore B).pull z (s.forms v) = s.forms (returnForm H B (rest B z) v) := by
  rw [shore, Deck.Down.via_pull, s.pull_forms, returnForm, map_inv, H.grade_one_pull]
  rfl

variable (H)

omit [ContinuousConstSMul G.Z G.Pt] in
theorem field_fixed : (H.coeff 1 B E).field =
    Deck.fixed (fun z => TensorProduct.map (returnForm H B (rest B z)) (E.rep (rest B z⁻¹))) := by
  ext v
  rw [HilbRep.mem_field]
  refine Iff.trans (Equiv.inv B).forall_congr_left ?_
  refine forall_congr' fun z => ?_
  change ((H.coeff 1 B E).ρ (rest B z⁻¹)) v = _ ↔ _
  dsimp only
  rw [map_inv, H.coeff_ρ, TensorProduct.mapL_apply]
  rfl

variable {H}

/-- All sections on the field curve, in the flow notation. -/
def fieldSections :
    (H.coeff 1 B E).field ≃ₗ[ℂ] Γₘ (s.fieldForms B E) :=
  (LinearEquiv.ofEq _ _ (field_fixed H B E)).trans
    ((s.shore B).repDown (E.rep.comp (rest B)) s.forms (fun z => returnForm H B (rest B z))
       (s.shore_pull B))

theorem fieldSections_app (x X) :
    (s.fieldSections B E x).app ((S.pre (coast B)).incl.obj X) =
      TensorProduct.map (Γₘ.eval X ∘ₗ l.forms) LinearMap.id x.val := by
  rw [fieldSections, LinearEquiv.trans_apply, Deck.Down.repDown_app]
  rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Product.Solo
