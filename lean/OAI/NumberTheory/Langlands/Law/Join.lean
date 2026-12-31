module

public import OAI.NumberTheory.Langlands.Law.Realizable
public import OAI.NumberTheory.Langlands.ActionA.ModCocone.Cocone

/-!
# The joining principle (statement, law form)

The principle below is an ingredient of Paper 4 `law:join`. The theorem there
is obtained by also realizing (mixing) to get descended representatives.

We express the kernel equality via a characterization of upper bounds, with
all ordinary PP conditions expressed in image-preimage normal form.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Law

open scoped Ac
open ActionA

variable {A B C D : Ac.{0}} [Tensor A]

/-- Length of the PP condition on `X` saying membership, after applying `f`,
in the image of `g`. -/
def TLaw.ppLen (L : TLaw C A) {X Y Z : C} (f : Mor X Y) (g : Mor Z Y) : ℝ :=
  L.mass X + L.rk g - L.rk (bip.desc f g)

def TLaw.nullity (L : TLaw C A) {X Y : C} (f : Mor X Y) : ℝ :=
  L.mass X - L.rk f

variable [Abel A] [Measured A]
  {S : ActionA C A} {U : ActionA B A} {V : ActionA D A}

/-- Upper bound for the PP-condition sup (`law:kernel`). -/
def KernelBound (S : ActionA C A) (P Q : TLaw C A) (X : C) (r : ℝ) : Prop :=
  ∀ (a : A), 0 < len A a → ∀ {Y Z : C} (f : Mor (S X a) Y) (g : Mor Z Y),
    P.ppLen f g ≤ Q.ppLen f g + r * len A a

variable {F : ModFun S U} {G : ModFun S V}

/-- A joint law witnessing the kernel optimum. -/
structure IsJoining (J : ModCocone F G) (P : TLaw B A) (Q : TLaw D A)
    (R : TLaw J.cat A) : Prop where
  compatible : Compatible J.action R
  left : R.pull J.left = P
  right : R.pull J.right = Q
  optimal : ∀ X r,
    R.nullity (J.edge X) ≤ r ↔ KernelBound S (P.pull F) (Q.pull G) X r

/-- Joining principle, at fixed coefficient category. -/
def JoinPrinciple (A : Ac.{0}) [Tensor A] [Abel A] [Measured A] : Prop :=
  ∀ {B C D : Ac.{0}} {S : ActionA C A} {U : ActionA B A} {V : ActionA D A}
    {F : ModFun S U} {G : ModFun S V} {J : ModCocone F G},
    J.Good → ∀ {P : TLaw B A} {Q : TLaw D A},
    Compatible U P → Compatible V Q → ∃ R, IsJoining J P Q R

end OAI.NumberTheory.Langlands.Law

