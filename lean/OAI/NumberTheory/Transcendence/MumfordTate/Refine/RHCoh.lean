module

public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.CubeMV
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.RH
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.Narrow
public import OAI.NumberTheory.Transcendence.Geo.Deligne.MV

/-! # Cubical descent via open and proper squares -/

@[expose] public section
open AlgebraicGeometry CategoryTheory Opposite
namespace OAI.NumberTheory.Transcendence.Cube

universe u

variable {S : Scheme.{0}} {ι : Type} [LinearOrder ι] [Fintype ι]
  {P : (SFT S)ᵒᵖ ⥤ Cx.{u}} (mv : Deligne.MV P)
include mv

/-- Initial segments of vanishing can be tested after valuation covers. -/
lemma rhLocal_vanish (D : Set ℤ) (hd : ∀ n ∈ D, n-1 ∈ D) :
    RHLocal (fun X : Cube ι ⥤ SFT S ↦ ∀ n ∈ D,
      Subsingleton (((cell X).coh P).H n)) := by
  simp only [vanish_cell_iff]
  constructor
  · intro X h n _
    exact acyclic_terms _ (fun a ↦ mv.empty (h a.unop)) n
  · intro W X Y Z wx wy xz yz sq exc hx hy hw n hn
    refine vanish_mv (Functor.whiskerRight (NatTrans.op xz) P)
      (Functor.whiskerRight (NatTrans.op yz) P)
      (Functor.whiskerRight (NatTrans.op wx) P)
      (Functor.whiskerRight (NatTrans.op wy) P)
      ?_ (hx n hn) (hy n hn) (hw _ (hd n hn))
    intro a
    exact mv.square (exc _) (SFT.isPullback_hom (sq _))

lemma rhLocal_acyclic :
    RHLocal (fun X : Cube ι ⥤ SFT S ↦ ((cell X).coh P).Acyclic) := by
  simpa [Cx.Acyclic] using rhLocal_vanish (ι := ι) mv Set.univ (by simp)

variable [Deligne.RatioBlowup] [AlgebraicGeometry.IsNoetherian S]

/-- Improved lower bound when each leg is surjective on valuation points. -/
lemma vanish_valSurj
    (b : ℤ) (hlow : ∀ X, ∀ n < b, Subsingleton ((P.obj (op X)).H n))
    (X : Cube ι ⥤ SFT S) (hx : IsCartesian X)
    (hc : ∀ i, valSurj (leg X i))
    (n : ℤ) (hn : n < b + Fintype.card ι) :
    Subsingleton (((cell X).coh P).H n) :=
  (rhLocal_vanish mv (Set.Iio _) (by simp only [Set.mem_Iio]; omega)).of_valSurj
    (fun _ hy hs ↦ vanish_split P hy hs b (fun _ ↦ hlow _)) X hx hc n hn

/-- Descent for a cube of a finite closed cover. -/
lemma acyclic_closedCover
    (X : Cube ι ⥤ SFT S) (hx : IsCartesian X)
    (hc : ∀ i, IsClosedImmersion (leg X i).hom)
    (hu : ∀ x, ∃ i, x ∈ Set.range (leg X i).hom) :
    ((cell X).coh P).Acyclic :=
  (rhLocal_acyclic mv).of_closedCover
    (fun _ hy ⟨i,hi⟩ ↦ acyclic_of_iso P hy i hi) X hx hc hu

/-- Pair comparison for any cohomology satisfying MV. -/
lemma qiso_toPair
    (X : Cube ι ⥤ SFT S) {U : SFT S}
    (j : U ⟶ X.obj empty) [Mono j]
    (h : Factors X j) (hx : IsCartesian X)
    (hc : ∀ i, IsClosedImmersion (leg X i).hom)
    (hu : Set.range j.hom ⊆ ⋃ i, Set.range (leg X i).hom) :
    (Cell.pull P (toPair X j h)).Qiso := by
  obtain ⟨Y,e,e',hy,hc',hu',w⟩ := narrow X j h hx hc hu
  exact qiso_pull_toPair P X j h Y e e' w (acyclic_closedCover mv Y hy hc' hu')

end OAI.NumberTheory.Transcendence.Cube
