module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Star
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Compare

/-! # Reduced extension on a setup -/

@[expose] public section

noncomputable section

/-! ## The reduced lift extension -/

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

open CategoryTheory FundamentalCurve Sites Forms

variable {k : Type} [Field k] [Points k] {D : Display k} {P : Type}
variable (U : Setup D P)

omit [Points k] in
/-- Saturation. -/
abbrev star : VSub U.ds := U.family.star

variable [AddCommGroup P] [Module ℝ P] [Lattice P]

/-- Reduced lift extension. -/
abbrev red := U.ext.reduce U.star

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

/-! ## Comparing reduced lift extensions -/

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Compare

open CategoryTheory FundamentalCurve.Sites FundamentalCurve.Forms

variable {k : Type} [Field k] [Points k]
  {D D' D'' : Display k} {P P' P'' : Type}
  [AddCommGroup P] [Module ℝ P] [Lattice P]
  [AddCommGroup P'] [Module ℝ P'] [Lattice P']
  [AddCommGroup P''] [Module ℝ P''] [Lattice P'']
  {U : Setup D P} {V : Setup D' P'} {W : Setup D'' P''}
  {F : DisplayMap D' D} {φ : P →ₗ[ℝ] P'}

variable (h : U.Compare V F φ)

variable [IsSite D] [IsSite D']
variable [U.Good] [V.Good] [HaveOmega k]

/-- Comparison of reduced extensions. -/
def redcmp : U.red.Comparison V.red F :=
  h.cmp.reduce (fun _ _ => h.mapping.star)

lemma presented_red {X x p y} (hx : U.red.Presented x p y) :
    V.red.Presented (h.t.app X x) (φ p) (h.d.app X y) :=
  ⟨h.presented hx.1,h.cmp.ready (fun _ _ => h.mapping.star) hx.2⟩
@[simp] lemma redcmp_t : h.redcmp.t = h.t := rfl
@[simp] lemma redcmp_d : h.redcmp.d = h.d := rfl
@[simp] lemma redcmp_p : h.redcmp.p = φ := rfl

lemma redcmp_id (h : U.Compare U (.id D) .id) :
    h.redcmp = Extension.Comparison.id U.red :=
  Extension.Comparison.ext (decMor_id ..) (decMor_id ..) rfl

lemma redcmp_along {F' : DisplayMap D' D} (h' : U.Compare V F' φ)
    (e : F.functor ⟶ F'.functor) (he : ∀ X, baseMap (e.app X) = 𝟙 _) :
    h.redcmp.along e = h'.redcmp :=
  Extension.Comparison.ext (decMor_along _ _ _ e he) (decMor_along _ _ _ e he) rfl

variable [IsSite D''] [W.Good]
  {G : DisplayMap D'' D'} {ψ : P' →ₗ[ℝ] P''}
  (h' : V.Compare W G ψ)

lemma redcmp_comp (h'' : U.Compare W (G.comp F) (ψ.comp φ)) :
    h.redcmp.comp h'.redcmp = h''.redcmp :=
  Extension.Comparison.ext (decMor_comp ..) (decMor_comp ..) rfl

lemma redcmp_coherent {H : DisplayMap D'' D} (h'' : U.Compare W H (ψ.comp φ))
    (e : (G.comp F).functor ⟶ H.functor) (he : ∀ X, baseMap (e.app X) = 𝟙 _) :
    (h.redcmp.comp h'.redcmp).along e = h''.redcmp :=
  Extension.Comparison.ext (decMor_coherent _ _ _ _ e he)
    (decMor_coherent _ _ _ _ e he) rfl

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Compare
