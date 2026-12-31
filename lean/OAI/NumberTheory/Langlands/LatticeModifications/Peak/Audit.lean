module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.BranchJoint
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Crew

/-!
# Pre-deferral criterion for branch ties

Reduce ultrafilter compatibility *on a boundary face* to compatibility
before collapsing there.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open DG Lab _root_.CategoryTheory Filter Topology


namespace Branch

variable {ι σ : Type} {S : Test ι} {L : Lab σ}

abbrev office (S : Test ι) (M : Metal) (f : S.Feasible M.C) := S.venue M.price f

/-- A width position for auditing. k is a uniform cap choice through
the position. -/
structure Cap (b : Branch S L) (z : σ → ℂ) (k : ℝ) : Prop where
  spot : z ∈ L.tube
  nonneg : 0 ≤ k
  funds (M : Metal) : M.price.Complete → ∀ f,
    (office S M f).Funds (b.route z) k (b.pay M f)

variable {I : Type} {U : UFrame I}

/-- Gathering readings on an ultraproduct of coefficients. -/
def Gather (b : Branch S L)
    (M : I → Metal) (K : BUP U (fun i => (M i).C))
    (h : K.MatchesNow (fun i => (M i).price))
    (f : ∀ i, S.Feasible (M i).C) (g : S.Feasible K.cat) :=
  let N : Metal := { C := K.cat, price := K.nowPrice (fun i => (M i).price) h.priced }
  let V := fun i => office S (M i) (f i)
  let W := office S N g
  let V' := Venue.mix U V
  let L' := (Catalog.family U V).bup
  ∃ F : V'.C ⟶ W.C,
    V'.Leg W S.cone (.id ι) (.id ι) F 1 ∧
    (∀ x : L'.pre.Obj, Tendsto (fun i => b.pay (M i) (f i) (x.1 i)) U.f
      (𝓝 (b.pay N g (F.obj (L'.ob x))))) ∧
    ∀ X : (S.Rep K.pre).Obj, ∃ x : L'.pre.Obj,
      (∀ i, Nonempty (x.1 i ≅ (K.eval i).enh.comp X)) ∧
      Nonempty (F.obj (L'.ob x) ≅ K.q.comp X)

/-- Criterion before deferral. -/
structure Audit (b : Branch S L) (D : ℕ) : Prop where
  safe : b.route.Safe L S.cone
  source : Finite ι
  face : Finite σ
  feasible (M : Metal) : M.price.Complete → S.Feasible M.C
  bench (M : Metal) : M.price.Complete → ∀ f, (office S M f).P.Bench D
  cap : ∃ k, b.Cap L.base k
  charge (M : Metal) : M.price.Complete → ∀ f,
    IsCharge (C := (office S M f).C.triCat) (b.pay M f)
  gather {I : Type} {U : UFrame I} [U.CI] (M : I → Metal) :
    (∀ i, (M i).price.Complete) → ∀ (K : BUP U (fun i => (M i).C)) h f g,
    b.Gather M K h f g
  display (M N : Metal) : M.price.Complete → N.price.Complete → ∀ F : Enh M.C N.C,
    ∀ r, (DMap.mk F).Shows M.price N.price r → ∀ f g,
    ∃ u : (office S M f).C ⟶ (office S N g).C,
      (office S M f).Leg (office S N g) S.cone (.id ι) (.id ι) u r ∧
      (∀ x, b.pay N g (u.obj x) = r * b.pay M f x) ∧
      (∀ x, Nonempty (u.obj x ≅ F.comp x))

end Branch

/-- From compatibility under gathering in the interior, deduce
compatibility after deferral and along a pure width ray. -/
class AuditLaw : Prop where
  tied {ι σ : Type} {S : Test ι} {L : Lab σ} {b : Branch S L} {D z k} :
    b.Audit D → b.Cap z k → b.Tied z k
  plumb {ι σ : Type} {S : Test ι} {L : Lab σ} {b : Branch S L} {D} {H : σ → ℚ} :
    b.Audit D → L.Pos (qr H) → b.Plumb H

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
