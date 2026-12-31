module

public import OAI.NumberTheory.Langlands.Price.PeakDef
public import OAI.NumberTheory.Langlands.BUP.UltraDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Rigid part and fixed width evaluations: statements

P4 price:scaled through price:collapse; one vertical variable at a time.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open DG Filter Topology CategoryTheory

variable {C : DGCat.{0}} [Stable C]
  {I : Type} {U : UFrame I} {K : BUP U (fun _ => C)}

/-- Input: a polynomial vertical family and a zoom sequence. -/
structure Zoom (K : BUP U (fun _ => C)) where
  priced : K.priced
  P : ℂ → Price C.triCat
  F : C.Obj → Polynomial ℂ
  D : ℕ
  d : ℕ
  Y : ℝ
  A : ℝ
  δ : I → ℝ

namespace Zoom

variable (p : Zoom K)

def comp (v : ℂ) (i : I) : Price C.triCat := zoom p.P p.d (p.δ i) v

def price (v : ℂ) : Price K.cat.triCat :=
  K.nowPrice (p.comp v) p.priced

structure Valid : Prop where
  drop : Drop p.P p.F p.D p.d p.Y p.A
  delta : Tendsto p.δ U.f (𝓝[>] 0)
  base : K.MatchesNow (p.comp Complex.I)

/-- Bounded masses along the imaginary axis (price:bounded; intended
equivalent to a sequence tending to zero, via monotonicity). -/
def Rigid (X : K.cat.Obj) : Prop :=
  ∃ b, ∀ t : ℝ, 0 < t → (p.price ⟨0,t⟩).mass X ≤ b

/-- Any display into the rigid part. For the whole rigid part
one takes a full subcategory with the induced price. -/
structure Source {E : TriCat.{0}} (H : Price E) (G : E ⥤ K.cat.Obj) : Prop where
  base : H.Display (p.price Complex.I) G
  rigid (X) : p.Rigid (G.obj X)

/-- An evaluator from E compatible with evaluation on representatives.
This typically arises from an induced functor to another ultraproduct,
but we don't need to assume that. We only use measured price data. -/
structure Evaluator {E : TriCat.{0}} (G : E ⥤ K.cat.Obj)
    {N : I → TriCat.{0}} (Q : ∀ i, Price (N i)) (L : ∀ i, C.Obj ⥤ N i)
    {M : TriCat.{0}} (R : Price M) (F : E ⥤ M) : Prop where
  exact : TriCat.Exact F
  charge (X) (x) : (K.ob x ≅ G.obj X) →
    Tendsto (fun i => (Q i).Z ((L i).obj (x.1 i))) U.f (𝓝 (R.Z (F.obj X)))
  mass (X) (x) : (K.ob x ≅ G.obj X) →
    Tendsto (fun i => (Q i).mass ((L i).obj (x.1 i))) U.f (𝓝 (R.mass (F.obj X)))
  r (p X x) : (K.ob x ≅ G.obj X) →
    Tendsto (fun i => (Q i).r p ((L i).obj (x.1 i))) U.f (𝓝 (R.r p (F.obj X)))

def tinyScale {N : I → TriCat.{0}} (Q : ∀ i, Price (N i)) (i : I) : Price (N i) :=
  (Q i).scale ((p.δ i)^p.d)⁻¹ 0

/-- Outputs for a given exponent γ. Constants B may depend on D, A
and an upper bound for a/Y. -/
structure Spec (γ : ℝ) (B : ℝ → ℝ) : Prop where
  match_all ⦃v⦄ : v ∈ uhp → K.MatchesNow (p.comp v)

  seed (X : C.Obj) (b : ℝ) :
    (∀ᶠ t in 𝓝[>] 0, (p.P ⟨0,t⟩).mass X ≤ b * t^p.d) →
    ∃ h : K.Bulk (fun _ => X), p.Rigid (K.ob ⟨_,h⟩)
  /-- Same rigid part under uniformly bounded horizontal change.
  This and full below let us work on a common rigid category. -/
  switch {q : Zoom K} :
    q.d = p.d → q.δ = p.δ → Drop q.P q.F q.D q.d q.Y q.A →
    (∃ c, ∀ᶠ t in 𝓝[>] 0, (p.P ⟨0,t⟩).Close (q.P ⟨0,t⟩) c) →
    q.Valid ∧ q.Rigid = p.Rigid

  stable (S : K.cat.Obj → Prop) : (∀ X, S X ↔ p.Rigid X) → Stable (K.cat.full S)
  full (S : K.cat.Obj → Prop) [Stable (K.cat.full S)] :
    (∀ X, S X ↔ p.Rigid X) →
    ∃ H : Price (K.cat.full S).triCat, p.Source H (K.cat.ι S).h ∧ H.Complete
  iso ⦃X Y⦄ : p.Rigid X → (X ≅ Y) → p.Rigid Y
  display {E : TriCat.{0}} {H : Price E} {G : E ⥤ K.cat.Obj} :
    p.Source H G → ∀ v ∈ uhp, H.Display (p.price v) G

  /-- Moving from zoom scale to fixed height, with bounded displacement
  and a mass bound in units Yᵈ. -/
  carry :
    ∀ᶠ i in U.f,
      (p.comp Complex.I i).Disp (p.P ⟨0,p.Y⟩) (2 * p.D) ∧
      ∀ X, (p.P ⟨0,p.Y⟩).mass X ≤ B 1 * p.Y ^ p.d * (p.comp Complex.I i).mass X

  /-- Coefficients at fixed scale. -/
  coeff (x : K.pre.Obj) :
    p.Rigid (K.ob x) → ∀ k, ∃ c,
      Tendsto (fun i => (p.F (x.1 i)).coeff k) U.f (𝓝 c) ∧
      (k < p.d → c = 0) ∧
      (k = p.d → c = (-1)^p.d * (p.price Complex.I).Z (K.ob x)) ∧
      p.Y^k * ‖c‖ ≤ B 1 * p.Y^p.d * (p.price Complex.I).mass (K.ob x)

  tiny_bounded {N : I → TriCat.{0}}
      {Q : ∀ i, Price (N i)} {L : ∀ i, C.Obj ⥤ N i} :
    (∀ᶠ i in U.f, ReadsBoundary p.P (p.δ i) (Q i) (L i)) →
    ∀ᶠ i in U.f,
      (p.comp Complex.I i).Sends (p.tinyScale Q i) (L i) (2 * p.D) ∧
      ∀ X, (p.tinyScale Q i).mass ((L i).obj X) ≤ B 1 * (p.comp Complex.I i).mass X

  tiny {N : I → TriCat.{0}}
      {Q : ∀ i, Price (N i)} {L : ∀ i, C.Obj ⥤ N i}
      {E M : TriCat.{0}} {H : Price E} {G : E ⥤ K.cat.Obj} {R : Price M} {F : E ⥤ M} :
    (∀ᶠ i in U.f, ReadsBoundary p.P (p.δ i) (Q i) (L i)) →
    p.Source H G → Evaluator G (p.tinyScale Q) L R F →
    H.Display R F

  fixed_bounded {N : TriCat.{0}} {Q : Price N} {L : C.Obj ⥤ N} {a r : ℝ} :
    0 < a → a/p.Y ≤ r → ReadsBoundary p.P a Q L →
    (p.P ⟨0,p.Y⟩).Sends Q L p.D ∧
    ∀ X, Q.mass (L.obj X) ≤ B r * (p.P ⟨0,p.Y⟩).mass X

  fixed {N : I → TriCat.{0}}
      {Q : ∀ i, Price (N i)} {L : ∀ i, C.Obj ⥤ N i}
      {E M : TriCat.{0}} {H : Price E} {G : E ⥤ K.cat.Obj} {R : Price M} {F : E ⥤ M}
      {a r : ℝ} :
    0 < a → a/p.Y ≤ r →
    (∀ᶠ i in U.f, ReadsBoundary p.P a (Q i) (L i)) →
    p.Source H G → Evaluator G Q L R F →
    H.FixedWidth R F p.d a (B r * (a/p.Y)^γ) (B r * (a/p.Y))

end Zoom

/-- Constants. -/
structure PeakConstants where
  γ : ℕ → ℝ
  bound : ℕ → ℝ → ℝ → ℝ
  pos D : 0 < γ D
  le_one D : γ D ≤ 1
  one_le D A r : 1 ≤ bound D A r

instance : Nonempty PeakConstants :=
  ⟨⟨fun _ => 1, fun _ _ _ => 1, fun _ => zero_lt_one, fun _ => le_rfl, fun _ _ _ => le_rfl⟩⟩

def PeakConstants.Valid (c : PeakConstants) : Prop :=
  ∀ {C : DGCat.{0}} [Stable C]
    {I : Type} {U : UFrame I} [U.CI] {K : BUP U (fun _ => C)}
    {p : Zoom K}, p.Valid → p.Spec (c.γ p.D) (c.bound p.D p.A)

def peak : PeakConstants := Classical.epsilon PeakConstants.Valid

/-- Peak scaling and fixed width theorem. -/
class PeakAPI : Prop where
  valid : peak.Valid

theorem Zoom.Valid.spec [PeakAPI] [U.CI] {p : Zoom K} (h : p.Valid) :
    p.Spec (peak.γ p.D) (peak.bound p.D p.A) :=
  PeakAPI.valid h

end OAI.NumberTheory.Langlands.Price
