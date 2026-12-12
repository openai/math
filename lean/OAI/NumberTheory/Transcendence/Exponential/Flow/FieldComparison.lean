module

public import OAI.NumberTheory.Transcendence.Exponential.Flow.BHCSpec

/-! # Absolute almost simplicity and integral points

Two comparisons:

* Testing absolute almost simplicity against all normal algebraic
  subgroups cut out over ℂ or only those cut out over qbar.
* Testing commensurability in the identity component or full group.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Flow

open Groups Matrix Bridge

namespace RealGroup

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Like `Absolute`, but only test normal subgroups defined over
the algebraic closure of ℚ (still using ℂ as universal domain, so
connectedness as usual). -/
structure AlmostSimpleOverQBar (G : Subgroup (GL ι ℂ)) : Prop where
  cutOut : CutOut ℚ (G : Set (GL ι ℂ))
  connected : ZConnected (G : Set (GL ι ℂ))
  nonabelian : ∃ x y : G, x * y ≠ y * x
  normal (H : Subgroup (GL ι ℂ)) (hp : H < G) (hc : CutOut qbar (H : Set (GL ι ℂ)))
    (hn : (H.subgroupOf G).Normal) (hz : ZConnected (H : Set (GL ι ℂ))) : H = ⊥

lemma realCC_le_realPoints (G : Subgroup (GL ι ℂ)) : realCC G ≤ realPoints G := by
  rintro _ ⟨x, _, rfl⟩
  exact x.property

end RealGroup

open RealGroup

def AbsoluteSimplicityComparison : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G : Subgroup (GL ι ℂ)),
    Absolute G ↔ AlmostSimpleOverQBar G

def IntegralComponentComparison : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G : Subgroup (GL ι ℂ)),
    CutOut ℚ (G : Set (GL ι ℂ)) →
    ((realCC G).subgroupOf (realPoints G)).FiniteIndex ∧
    ∀ Γ : Subgroup (realCC G),
      Γ.Commensurable (integralPoints (realCC G)) ↔
        (Γ.map (Subgroup.inclusion (realCC_le_realPoints G))).Commensurable (integralPoints (realPoints G))

end OAI.NumberTheory.Transcendence.Exponential.Flow
