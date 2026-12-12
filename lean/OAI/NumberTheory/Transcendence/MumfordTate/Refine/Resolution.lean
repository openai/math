module

public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.RefineDegree
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.SmoothCover
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.PeelCoh

/-! # Smooth affine resolution via cubical descent

Successively replace in each cell degree from bottom through n+1;
then cut off remaining higher degrees by simple truncation.
-/

public section
open AlgebraicGeometry CategoryTheory
namespace OAI.NumberTheory.Transcendence.Refine
open Cell Cube

variable {S : Scheme.{0}}

lemma betti_vanish (s : S.pt ℂ) (A : Type) [AddCommGroup A] (X : Cell (SFT S)) (n : ℤ)
    (h : ∀ i, n < X.deg i) :
    Subsingleton (X.HB s A n) := by
  have : Subsingleton ((X.coh (Betti.via (SFT.anFunctor s) A)).E n) := by
    constructor
    intro x y
    apply coh_ext'
    intro i q e
    have hi : q < 0 := by have := h i; omega
    exact (Betti.isGE q hi).elim ..
  change Subsingleton ((X.coh (Betti.via (SFT.anFunctor s) A)).H n)
  infer_instance

lemma BettiIsoThrough.cut (X : Cell (SFT S)) (n : ℤ) :
    BettiIsoThrough n (X.through (n+1)).incl := by
  intro s A _ m hm
  exact (X.through (n+1)).bijective_pull_incl _
    (betti_vanish s A _ m (fun i ↦ lt_trans (by omega) (X.through_high _ i)))
    (betti_vanish s A _ (m+1) (fun i ↦ lt_of_le_of_lt (by omega) (X.through_high _ i)))

section general
variable {P : MorphismProperty (SFT S)} [P.IsStableUnderBaseChange] [P.IsMultiplicative]
  [PunchIso.{0,0,0,1,0}]

lemma resolve_with_covers (bound : CubeBound P)
    (Q : SFT S → Prop) (of_iso : ∀ {X Y}, Q Y → (X ≅ Y) → Q X)
    (cover : ∀ X, ∃ (Y : SFT S) (f : Y ⟶ X), Q Y ∧ P f)
    (X : Cell (SFT S)) (n : ℤ) :
    ∃ (Y : Cell (SFT S)) (f : Y ⟶ X), BettiIsoThrough n f ∧ ∀ i, Q (Y.X i) := by
  obtain ⟨d,hd⟩ := bddBelow_deg X
  suffices h : ∀ r : ℕ, ∃ (Y : Cell (SFT S)) (f : Y ⟶ X), BettiIsoThrough n f ∧
      ∀ i, Y.deg i < d + r → Q (Y.X i) by
    obtain ⟨Y,f,hf,hq⟩ := h (n+2-d).toNat
    refine ⟨_,_, (.cut Y n : BettiIsoThrough ..).comp hf, ?_⟩
    intro i
    exact hq i.val (lt_of_le_of_lt i.prop (by omega))
  intro r
  induction r with
  | zero =>
    exact ⟨X, 𝟙 _, .ofIso _ _, fun i hi ↦ False.elim (by have := hd i; omega)⟩
  | succ r ih =>
    obtain ⟨Y,f,hf,hq⟩ := ih
    have cov (i) : ∃ (U : SFT S) (g : U ⟶ Y.X i), Q U ∧ P g ∧
        (Y.deg i < d + r → IsIso g) := by
      by_cases h : Y.deg i < d + r
      · exact ⟨_,𝟙 _,hq i h,P.id_mem _,fun _ ↦ inferInstance⟩
      · obtain ⟨_,g,q,p⟩ := cover (Y.X i)
        exact ⟨_,g,q,p,fun h' ↦ (h h').elim⟩
    choose U g q p t using cov
    obtain ⟨Z,k,hk,h⟩ := refine_degree bound n (d+r) Y g p t
    refine ⟨_,_, hk.comp hf, ?_⟩
    intro j hj
    obtain ⟨i,hij,old,new⟩ := h j
    by_cases hi : Y.deg i < d + r
    · obtain ⟨e⟩ := old hi; exact of_iso (hq i hi) e
    · obtain ⟨e,-⟩ := new (by omega) (by omega)
      exact of_iso (q i) e

end general

class RHBound : Prop where
  bound (K : Type) [Field K] : CubeBound (valSurj (S := Sp K))

theorem SmoothAffineResolution.assemblyStep [PunchIso.{0,0,0,1,0}] [RHBound]
    [Resolution] [SnPair.ProjectiveInputs] [Deligne.RatioBlowup] :
    SmoothAffineResolution where
  compact {K} _ _ X n := by
    obtain ⟨Y,f,hf,hy⟩ := resolve_with_covers (RHBound.bound K)
      SmoothAffine SmoothAffine.of_iso exists_smoothAffine_cover X n
    obtain ⟨Z,⟨e⟩,hz⟩ := exists_compactification Y hy
    exact ⟨Z,e.hom ≫ f, fun i ↦ (hz i).2, .comp (.ofIso _ _) hf⟩

end OAI.NumberTheory.Transcendence.Refine
