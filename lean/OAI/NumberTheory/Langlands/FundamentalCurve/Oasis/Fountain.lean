module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightFacts.Signal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Arrives

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Oasis

open CategoryTheory.Langlands

open Filter AG ED ArithmeticIntersections Arith HeightFacts
open Division Section Section.Geo
open scoped Ac Topology

variable [Curve] [OriginData] [LineData] [Division] [Realize] [ClearNight]
attribute [local instance] ClearNight.panes

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
  {s : ∀ i, Scalar (R i)} {p : Passage U R S}
  {d e : Type} [Fintype d] [Fintype e]


abbrev Team (R : Arith) (d : Type) [Fintype d] := Assignment d R.B
abbrev File (R : I → Arith) (d : Type) [Fintype d] := ∀ i, Team (R i) d
abbrev Glow {S : Arith} (A : Team S d) (B : Team S e) (C : Team S (d ⊕ e)) :=
  (skyHorizon d e).Glow (tensorBi S.B) A B C

structure Ready (U : UFrame I) (s : ∀ i, Scalar (R i)) (F : File R d) : Prop where
  elliptic (i) : Elliptic (s i).target (F i)
  diag (x : d → ℤ) : UI U (fun i => F i (line (Width.diag (fun j => x j))))

structure Crossing (p : Passage U R S) (F : File R d) (A : Team S d) where
  bridge {X} (hx : vb X) : Bridge p (fun i => F i X) (A X)
  arrives {X Y} (hx : vb X) (hy : vb Y) (f : Mor X Y) :
    (bridge hx).Arrives (bridge hy) (fun i => (F i).map f) (A.map f)

def dew (p : Passage U R S) (s : ∀ i, Scalar (R i)) : Scalar S :=
  fun a => p.unit.mor p.unit (fun i => s i a)

def Glitters {F : File R d} {G : File R e} {H : File R (d ⊕ e)}
    {A B C} (a : Crossing p F A) (b : Crossing p G B) (c : Crossing p H C)
    (u : ∀ i, Glow (F i) (G i) (H i)) (v : Glow A B C) : Prop :=
  ∀ X Y (hx : vb X) (hy : vb Y),
    (c.bridge ((skyHorizon d e).bundle hx hy)).Arrives ((a.bridge hx).tensor (b.bridge hy))
      (fun i => (u i).hom X Y) (v.hom X Y)

def base (A : Team S d) := brank ((lines A) 0)

def internalGram (A : Team S d) := gram (lines A)
def heightPair (t : Scalar S) (A : Team S d) (B : Team S e) :=
  t.pair (lines A) (lines B)

/-- Termwise passage for elliptic families, for every list of marks. -/
structure Fountain (p : Passage U R S) (s : ∀ i, Scalar (R i)) : Prop where
  scalar : (dew p s).Valid
  exists_cross {d : Type} [Fintype d] {F : File R d} :
    Ready U s F → ∃ A, Nonempty (Crossing p F A)
  elliptic {d : Type} [Fintype d] {F : File R d} {A} :
    Ready U s F → Crossing p F A → Elliptic (dew p s).target A
  products {d e : Type} [Fintype d] [Fintype e]
      {F : File R d} {G : File R e} {H : File R (d ⊕ e)} :
    Ready U s F → Ready U s G →
    (∀ i, BundleProduct (s i) (F i) (G i) (H i)) → Ready U s H
  glows {d e : Type} [Fintype d] [Fintype e]
      {F : File R d} {G : File R e} {H : File R (d ⊕ e)} {A B C}
      (a : Crossing p F A) (b : Crossing p G B) (c : Crossing p H C)
      (u : ∀ i, Glow (F i) (G i) (H i)) : ∃ v, Glitters a b c u v
  rank {d : Type} [Fintype d] {F : File R d} {A} :
    Crossing p F A → Tendsto (fun i => base (F i)) U.f (𝓝 (base A))
  internal {d : Type} [Fintype d] {F : File R d} {A} :
    Ready U s F → Crossing p F A → 0 < base A →
    ∀ x y, Tendsto (fun i => internalGram (F i) x y) U.f (𝓝 (internalGram A x y))
  height {d e : Type} [Fintype d] [Fintype e]
      {F : File R d} {G : File R e} {A B} :
    Ready U s F → Crossing p F A → 0 < base A →
    Ready U s G → Crossing p G B → 0 < base B →
    ∀ x y, Tendsto (fun i => heightPair (s i) (F i) (G i) x y) U.f
      (𝓝 (heightPair (dew p s) A B x y))

end OAI.NumberTheory.Langlands.FundamentalCurve.Oasis
