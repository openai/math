module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Setting
public import OAI.NumberTheory.Langlands.LatticeModifications.Manifest

/-!
# Rectangular posters and landing

A poster conveys, slot by slot, the places where a bill is paying for
real offsets. These rectangles need not give compatible labels at every
location. The sub-budget for posters lacking that guarantee can be made
arbitrarily small.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign

open Set Filter _root_.Topology MulOpposite
open FieldSetup MGL Sampling

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {I D X : Type}

def Poster (l : S.Scope p) (I : Type) := I → l.geometry.Foot

namespace Poster

instance : CoeFun (Poster l I) (fun _ => I → l.geometry.Foot) := ⟨id⟩

def area [Fintype I] (a : Poster l I) := ∏ i, (a i).area

lemma area_nonneg [Fintype I] (a : Poster l I) : 0 ≤ a.area :=
  Finset.prod_nonneg fun _ _ => Plaque.Geo.Foot.area_nonneg _

def Trace (a : Poster l I) (x : I → AutoSpace S.n F) :=
  ∀ i, x i ∈ (a i).trace

def Thin (a : Poster l I) (Ω : I → AutoSpace S.n F → Set (Offset S.n F)) :=
  ∀ i, ↑(a i).mask ⊆ Ω i (a i).base

end Poster

/-- Interpret abstract labels as physical slot labels. Support can designate,
for example, a submask of joint labels in a two-slot experiment. -/
structure Landing (_l : S.Scope p) (I D : Type) where
  label : D → I → AutoSpace S.n F
  support : Set D

namespace Landing

variable (L : Landing l I D)

def Bounded (s : Set D) :=
  s ⊆ L.support ∧ ∃ K : Set (I → AutoSpace S.n F), IsCompact K ∧ MapsTo L.label s K

/-- The patch packets pay for their selected labels. -/
structure Honest (b : Packet D (Poster l I)) : Prop where
  bounded : L.Bounded b.sel
  locates (d) (hd : d ∈ b.sel) :
    ∃ x, b.foot.Trace x ∧ ∀ i, l.geometry.Blur (L.label d i) (x i)

/-- Every label in the poster corresponds to selected data. -/
def Prime (b : Packet D (Poster l I)) :=
  ∀ x, b.foot.Trace x → ∃ d ∈ b.sel, L.label d = x

/-- Also homogeneous for finitely many tests. -/
def Pure (tests : Finset (Set D)) (b : Packet D (Poster l I)) :=
  L.Prime b ∧ ∀ s ∈ tests, ∀ x ∈ b.sel, ∀ y ∈ b.sel, (x ∈ s ↔ y ∈ s)

variable [Fintype I] {J : Type} [Group J] [TopologicalSpace J]
  [MulAction Jᵐᵒᵖ D] {P : Plaques J D}

/-- Sharp rectangular transversal budget for any plaque root. -/
def Tame (wt : PlaqueRoot P → ℝ) :=
  ∀ (Ω : I → AutoSpace S.n F → Set (Offset S.n F)), (∀ i x, Ω i x ∈ 𝓝 1) →
  ∀ tests : Finset (Set D), (∀ s ∈ tests, s ∈ P.large) →
  ∀ r : PlaqueRoot P, ∀ ε > 0,
  ∃ M : Manifest (Packet D (Poster l I)),
    (∀ b, (M b).sel ⊆ r.S ∧ (M b).sel.Nonempty) ∧
    (∀ b, L.Honest (M b) ∧ (M b).foot.Thin Ω) ∧
    Charts L.Bounded r M ∧
    Budget (fun b => (M b).foot.area) (wt r + ε) ∧
    Exceptions (fun b => (M b).foot.area) (fun b => L.Pure tests (M b)) ε

variable {L} {wt : PlaqueRoot P → ℝ}

lemma Tame.canvas (h : L.Tame wt) (B : Booth P X) (c : ℝ)
    (Ω : X → I → AutoSpace S.n F → Set (Offset S.n F))
    (hΩ : ∀ x i d, Ω x i d ∈ 𝓝 1)
    (tests : X → Finset (Set D)) (ht : ∀ x, ∀ s ∈ tests x, s ∈ P.large) :
    Canvas B L.Bounded wt Poster.area
      (fun b => L.Honest b.toPacket ∧ b.foot.Thin (Ω b.x))
      (fun b => L.Pure (tests b.x) b.toPacket) c := by
  classical
  intro r t _ ε hε
  obtain ⟨M,hM,hon,ch,bu,ex⟩ := h
    (fun i d => ⋂ x ∈ t, Ω x i d) (fun _ _ =>
      (biInter_finset_mem _).mpr fun _ _ => hΩ ..)
    (t.biUnion tests) (fun s hs => by obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp hs; exact ht x s hx)
    r ε hε
  refine ⟨M,hM,fun b x hx => ⟨(hon b).1, fun i => ((hon b).2 i).trans
    (iInter₂_subset x hx)⟩,ch,bu,fun x hx s hs => ex s ?_⟩
  intro b hb hp
  exact hs b hb ⟨hp.1,fun z hz => hp.2 z (Finset.mem_biUnion.mpr ⟨x,hx,hz⟩)⟩

end Landing
end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
