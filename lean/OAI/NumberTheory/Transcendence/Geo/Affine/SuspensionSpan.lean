module

public import OAI.NumberTheory.Transcendence.Geo.Affine.Suspension
public import OAI.NumberTheory.Transcendence.Geo.An.Set
public import OAI.NumberTheory.Transcendence.Geo.Betti.SubH

/-! # Cohomological span property for a suspension (spec)
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.TopAffine

open Betti Set SFT

/-- Property of a diagram `A → B ← C → D` implying that a subspace
of `B` disjoint from the image of `A` is a subquotient of `D`. -/
def GoodSpan {A B C D : Type*} [Zero D]
    (f : A → B) (g : C → B) (h : C → D) : Prop :=
  Function.Surjective g ∧ ∀ x, h x = 0 → ∃ y, g x = f y

lemma GoodSpan.transfer {A B C D A' B' C' D' : Type*} [Zero D] [Zero D']
    {f : A → B} {g : C → B} {h : C → D} {f' : A' → B'} {g' : C' → B'} {h' : C' → D'}
    (s : GoodSpan f g h)
    (a : A → A') (b : B → B') (c : C → C') (d : D → D')
    (hf : ∀ x, b (f x) = f' (a x))
    (hg : ∀ x, b (g x) = g' (c x))
    (hh : ∀ x, d (h x) = h' (c x))
    (hb : Function.Surjective b) (hc : Function.Surjective c)
    (hd : ∀ x, d x = 0 → x = 0) :
    GoodSpan f' g' h' := by
  constructor
  · intro x'
    obtain ⟨x,rfl⟩ := hb x'
    obtain ⟨y,rfl⟩ := s.1 x
    exact ⟨_, (hg y).symm⟩
  · intro x' hx
    obtain ⟨x,rfl⟩ := hc x'
    obtain ⟨y,hy⟩ := s.2 x (hd _ ((hh x).trans hx))
    exact ⟨a y, by rw [← hg, hy, hf]⟩

variable {K : Type} [Field K] {D X : SchFT K} {d : D ⟶ X}

lemma Suspension.over (S : Suspension d) (s : (Sp K).pt ℂ) (x) :
    S.q.an s (S.k.an s x) = (fst _ _).an s x := by
  rw [← ContinuousMap.comp_apply, ← comp_an, S.k_q]

lemma Suspension.mapsTo (S : Suspension d) (s : (Sp K).pt ℂ) (Y : Set (X.pt s)) :
    MapsTo (S.k.an s) ((fst _ _).an s ⁻¹' Y) (S.q.an s ⁻¹' Y) := by
  intro x hx
  rw [mem_preimage, S.over]
  exact hx

def SuspensionSpan : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (s : (Sp K).pt ℂ) (F : Type) [Field F]
    {D X : SchFT K} (d : D ⟶ X) [IsClosedImmersion d.hom]
    (S : Suspension d) {B Y : Set X.X} (hb : B ⊆ Y),
    IsClosed B → Y = range d.hom ∪ B → ∀ j : ℤ, GoodSpan
      (subPull F _ (mapsTo_preimage ((fst X (Gm K)).an s) (X.anSet s Y)) j)
      (subPull F _ (S.mapsTo s (X.anSet s Y)) j)
      (subForget F (preimage_mono (f := S.q.an s) (anSet_mono s hb)) j)

end OAI.NumberTheory.Transcendence.TopAffine
