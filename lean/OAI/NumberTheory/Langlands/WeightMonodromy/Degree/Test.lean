module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Degree.Count
public import OAI.NumberTheory.Langlands.WeightMonodromy.Degree.Perm

/-!
# From a separating specialization to a bound
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Degree

open FRep

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {E : IntermediateField ℚ (AlgClosure ℚ)}
  {X V W : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
  {σ τ : Gal(AlgClosure ℚ/E)}
open Subgroup (zpowers mem_zpowers)
variable {Γ : Type} [Group Γ]
variable {π : AbsGal F →* Γ} {δ : Γ} {J : Type}
  {f : J → Gal(AlgClosure ℚ/E)} {y : Fiber π δ} {g : AbsGal y.K}

/-- Separating good Frobenius. -/
structure Test (X : FRep (QpBar p) (AbsGal F)) (ι : AlgClosure ℚ →+* QpBar p)
    (f : J → Gal(AlgClosure ℚ/E)) (y : Fiber π δ) (g : AbsGal y.K) : Prop where
  good : Good (X.galRes y.f) g
  sep : ∀ i j, (∀ n : ℕ, Agree (X.galRes y.f) ι (f i) (f j) (g^n)) →
    On X ι (f i) (f j) y

variable {G : Type} [Group G] {U : FRep (QpBar p) G} {s : G}

/-- Algebraic point representing (the semisimple part of) g. -/
structure PointOf (X : FRep (QpBar p) (AbsGal F)) (g : AbsGal F)
    (U : FRep (QpBar p) G) (s : G) : Prop where
  split : Split U (fun _ : Unit => s)
  roots : U.roots s = X.roots g
  dim : U.dim = X.dim
  labels : ∀ ⦃V⦄, X.TensorGenerated V → ∃ W, U.TensorGenerated W ∧
    ∀ n : ℕ, W.char (s ^ n) = V.char (g ^ n)

variable [TraceTheorem]

theorem Test.record (z : Test X ι f y g) (h : HY X ι E)
    (pnt : PointOf (X.galRes y.f) g U s)
    {r : ℕ} (hr : Nat.card (values U s) ≤ r)
    {Ω : Type} (w : Ω ↪ Equiv.Perm (values U s)) (hw : ∀ u, Realize (w u)) :
    Record X ι f y r Ω := by
  have h' := h.res y.f
  obtain ⟨c,hc⟩ := perm_code pnt.split (show RootsOver ι E _ by
    rw [pnt.roots]
    exact z.good.roots h')
  refine record_of_code hr (fun i u => c (f i) * w u)
    (fun _ _ _ e => w.injective (mul_left_cancel e)) ?_
  intro i j u v e
  apply z.sep
  intro n V W Z a b
  obtain ⟨Y,m,tr⟩ := pnt.labels a.left
  obtain ⟨t,t1,t2⟩ := a.read h' z.good n
  obtain ⟨q,q1,q2⟩ := b.read h' z.good n
  obtain rfl : t = q := ι.injective (t1.symm.trans q1)
  rw [t2,q2,hc _ _ _ _ (hw u) (hw v) e m n t ((tr n).trans t1)]

theorem Test.simple (z : Test X ι f y g) (h : HY X ι E)
    (pnt : PointOf (X.galRes y.f) g U s) :
    Record X ι f y X.dim Unit :=
  z.record h pnt (card_values_le.trans_eq pnt.dim)
    ⟨fun _ => 1, fun _ _ _ => Subsingleton.elim _ _⟩ (fun _ => realize_one)
