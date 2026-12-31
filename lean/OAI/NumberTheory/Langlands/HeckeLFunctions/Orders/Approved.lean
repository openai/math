module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Markings
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

/-! # The setup from orders and approvals -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Orders

open CategoryTheory FundamentalCurve.Sites FundamentalCurve.Forms

variable {k : Type} [Field k] {D D' : Display k} {P P' : Type}
variable (L : Orders D P) (L' : Orders D' P') (α : Approvals D) (β : Approvals D')

/-- System of denominators. -/
def denominators : Denominators D where
  den := L.denom
  saturated := Denom.dvd
  map f _ h := Denom.pull h f

/-- The setup with these orders and approvals. -/
def setup : Lift.Setup D P where
  ord := L
  family := α.family L.denominators False

lemma setup_denom (X) : ((L.setup α).dec X).denom = L.denom X := rfl

lemma setup_approvedBy (X) : ((L.setup α).dec X).ApprovedBy (α.approved X) :=
  α.approvedBy _ _ _

lemma setup_trusted (X m) :
    ((L.setup α).dec X).Trusted m ↔
      ∃ x : Clock X.base.unop, x.mask = m ∧ x.component ∈ α.approved X :=
  α.trusted_iff ..

variable [AddCommGroup P] [Module ℝ P] [Lattice P]

lemma denominators_exact [L.Law] (h : L.Gates) : L.denominators.Exact :=
  fun f _ => h.exact f

lemma setup_good (hl : L.Law) (hg : L.Gates) : (L.setup α).Good where
  law := hl
  gates := hg
  exact := α.family_exact _ _ (L.denominators_exact hg)
  denom _ := rfl

variable {L L' α β}
variable [AddCommGroup P'] [Module ℝ P'] [Lattice P']
variable {F : DisplayMap D' D} {φ : P →ₗ[ℝ] P'}

lemma Comparable.setup (h : L.Comparable L' F φ)
    (ha : ∀ X, α.approved (F.obj X) ⊆ β.approved X) :
    (L.setup α).Compare (L'.setup β) F φ where
  mapping := Approvals.mapping _ ha (fun _ _ => h.denom) id
  ord := h

lemma Comparable.setup_select [HaveComponent k] (h : L.Comparable L' F φ)
    (ha : ∀ X, ∀ c ∈ α.approved (F.obj X), ∃ e, c.select e ∈ β.approved X) :
    (L.setup α).Compare (L'.setup β) F φ where
  mapping := Approvals.mapping_select _ ha (fun _ _ => h.denom) id
  ord := h

end OAI.NumberTheory.Langlands.HeckeLFunctions.Orders
