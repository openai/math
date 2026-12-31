module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Music
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Whistle
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.InclRing
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.DepotKeys

/-! # Inclusion music -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open _root_.CategoryTheory DG Emission Supply PIT

open Cache Cache.Freight Filter Probe
open scoped Ac


namespace InclLeg

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {F : Face} {m n : S.Records}
    {α : house x U F m ⟶ house x U F n}
    {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ F}
variable (g : InclLeg α) (l : InclDial x U F m n d s)
variable (k : Whistle x U F n (stamp x U F m n))

/-- Right (new) canonical pole. -/
abbrev echo : Pole x U F n d s g.common := ⟨l.tgt,.id _⟩

/-- Middle fee across inclusion. -/
abbrev fee (v : (net x U F m).Obj) (t : σ → ℚ) :=
  (ULPlan.rankedJump (g.sameYear l v (bundle d t))).hom

/-- Allow the inclusion carrier toll (new end returns via `k`). -/
inductive Chime :
    ∀ v w, ((g.pole l).rate v ≅ (g.echo l).rate w) → Prop where
  | hear (v : (net x U F m).Obj) i
    (h : ∀ᶠ t in atTop,
      Germs.rep i.hom t = g.fee l v t ≫ₐ (g.echo l).echo k v.val t) :
    Chime v.val v.val i

abbrev beat : Beat (g.pole l) (g.echo l) := g.Chime l k

/-- The chamber relation includes a full family of carriers. -/
def Allows (c : Carriers α) : Prop :=
  ∃ i : (pos x U F m).post α.h ≅ (pos x U F n).pre g.inc.graph,
    ∀ v, c v (g.inc.graph.obj v) (Graph.Rep.isoAt i v)

lemma allows (g : InclLeg α) : g.Allows (fun _ _ _ => True) :=
  ⟨g.linked.carries.some,fun _ => trivial⟩

end InclLeg

class HornLaw : Prop where
  music {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {F : Face} {m n : S.Records}
    {α : house x U F m ⟶ house x U F n}
    {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ F}
    (g : InclLeg α) (l : InclDial x U F m n d s)
    (k : Whistle x U F n (stamp x U F m n)) {p t} {c : Carriers α} :
    x.Grown U p t F m → x.Grown U p t F n → Sunny s →
    k.ok → g.Allows c → Music α c (g.beat l k)

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
