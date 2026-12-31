module

public import OAI.NumberTheory.Langlands.ULPlan.Fun

/-!
# Componentwise maps of ultralimits

An exact weight-preserving family which sends admissible sequences
to admissible sequences gives a functor on ultralimits (`pass_family`,
`sendFamily`). Includes reindexing.

Also natural transformations for `send`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open Filter
open scoped Ac ENNReal Topology

universe u v w z u' v'

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
variable {J : Type w} {V : UFrame J} {D : J → Ac.{z}} [∀ j, Abel (D j)]
variable (P : ULPlan U C) (Q : ULPlan V D)
variable (r : J → I) (F : ∀ j, AF (C (r j)) (D j))

/-- Condition for passing to limits. -/
abbrev PassFamily : Prop :=
  P.Pass Q (fun j => (P.eval (r j)).seq (F j))

theorem pass_family
    (hr : Tendsto r V.f U.f)
    (ho : ∀ x, P.ok x → Q.ok (fun j => F j (x (r j))))
    (he : ∀ᶠ j in V.f, (F j).Exact)
    (hw : ∀ᶠ j in V.f, ∀ X, Q.weight j (F j X) = P.weight (r j) X) :
    P.PassFamily Q r F where
  ok X := ho _ (P.ok_eval X)
  exact := he.mono fun _ h => (P.eval_exact _).seq h
  mass X := by
    refine tendsto_nhds_unique (Q.tendsto_mass _) (((P.tendsto_seqLength X).comp hr).congr' ?_)
    exact hw.mono fun _ h => (h _).symm

variable (h : P.PassFamily Q r F)
variable [Serre.Available.{max u v}] [Serre.Available.{max w z}]

abbrev sendFamily : AF P.cat Q.cat :=
  P.send Q _ h

theorem rep_sendFamily (X : P.cat) (j : J) :
    (P.sendFamily Q r F h X).rep j = F j (X.rep (r j)) := rfl

theorem sendFamily_map (X Y : P.cat) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    (P.sendFamily Q r F h).map (P.map X Y f) =
      Q.map (P.sendFamily Q r F h X) (P.sendFamily Q r F h Y)
        (fun j => (F j).map (f (r j))) :=
  P.send_map Q _ h X Y f

theorem sendFamily_sub (X : P.cat) (s : ∀ i, Sb (X.rep i)) :
    (P.sendFamily Q r F h).sub (P.sub X s) =
      Q.sub (P.sendFamily Q r F h X) (fun j => (F j).sub (s (r j))) :=
  (P.send_sub Q _ h X s).trans (Q.sub_congr _ fun j => by
    erw [(P.eval_exact _).seq_sub, eval_rawSub])

section

variable {K : Type u'} {W : UFrame K} {E : K → Ac.{v'}} [∀ k, Abel (E k)]
variable [Serre.Available.{max u' v'}]
variable (R : ULPlan W E)

theorem sendFamily_seq (s : K → J) (G : ∀ k, AF (D (s k)) (E k)) (g : Q.PassFamily R s G)
    (p : P.PassFamily R (fun k => r (s k)) (fun k => (F (s k)).seq (G k))) :
    (P.sendFamily Q r F h).seq (Q.sendFamily R s G g) =
      P.sendFamily R (fun k => r (s k)) (fun k => (F (s k)).seq (G k)) p := by
  refine P.fun_ext (fun _ => rfl) ?_
  intro X Y f
  rewrite [AF.seq_map, P.sendFamily_map Q, Q.sendFamily_map R, P.sendFamily_map R]
  rfl

end

section

variable (F₁ F₂ : ∀ j, AF P.Seq (D j)) (h₁ : P.Pass Q F₁) (h₂ : P.Pass Q F₂)

/-- Natural transformation on ultralimits. -/
def sendAT (α : ∀ j, AT (F₁ j) (F₂ j)) : AT (P.send Q F₁ h₁) (P.send Q F₂ h₂) where
  app X := Q.map _ _ fun j => (α j).app (P.repr X)
  natural := by
    refine P.natural (P.send Q F₁ h₁) (P.send Q F₂ h₂)
      (fun X => Q.map _ _ fun j => (α j).app (P.repr X)) ?_
    intro X Y f
    rw [P.send_map Q, P.send_map Q, ← Q.map_seq, ← Q.map_seq]
    exact Q.map_congr _ _ fun j => (α j).natural _

theorem sendAT_app (α : ∀ j, AT (F₁ j) (F₂ j)) (X : P.cat) :
    (P.sendAT Q F₁ F₂ h₁ h₂ α).app X = Q.map _ _ fun j => (α j).app (P.repr X) := rfl

/-- Likewise for natural isomorphisms. -/
def sendAI (α : ∀ j, AI (F₁ j) (F₂ j)) : AI (P.send Q F₁ h₁) (P.send Q F₂ h₂) where
  app X := Q.iso _ _ fun j => (α j).app (P.repr X)
  natural f := (P.sendAT Q F₁ F₂ h₁ h₂ (fun j => ⟨_, (α j).natural⟩)).natural f

theorem sendAI_app (α : ∀ j, AI (F₁ j) (F₂ j)) (X : P.cat) :
    (P.sendAI Q F₁ F₂ h₁ h₂ α).app X = Q.iso _ _ fun j => (α j).app (P.repr X) := rfl

end

end OAI.NumberTheory.Langlands.ULPlan
