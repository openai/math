module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Lit

/-! Word tolls at pairs. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion Spindle Matrix
open scoped Classical
set_option autoImplicit false

variable {Λ : Type} (τ : BaseToll Λ) {w v : Tree}

namespace Lane

lemma sum {R : Type} [AddCommMonoid R] (f : Lane (w.pair v) → R) :
    ∑ i, f i = ∑ i, f (fst w v i) + ∑ i, f (snd w v i) := by
  simp only [Fintype.sum_prod_type]
  exact Fintype.sum_sum_type _

lemma symm (h : ∀ k, (τ k).IsSymm) (w) (l) : (wordToll τ w l).IsSymm := by
  ext ⟨i,a⟩ ⟨j,b⟩
  obtain rfl|hne := eq_or_ne i j
  · simp [wordToll]; exact (h _).apply _ _
  · simp [wordToll,hne,hne.symm]

lemma bilinear {R : Type} [CommRing R] (φ : ℤ →+* R)
    (l : (w.pair v).pos → Λ) (x y : Lane (w.pair v) → R) :
    x ⬝ᵥ (wordToll τ (w.pair v) l).map φ *ᵥ y =
    (x ∘ fst w v) ⬝ᵥ (wordToll τ w (l ∘ Sum.inl)).map φ *ᵥ (y ∘ fst w v) +
    (x ∘ snd w v) ⬝ᵥ (wordToll τ v (l ∘ Sum.inr)).map φ *ᵥ (y ∘ snd w v) := by
  simp [mulVec,dotProduct,sum,wordToll,fst,snd]
  simp [Tree.pos,Tree.shape,Shape.pos]


lemma bilinear_int (l : (w.pair v).pos → Λ) (x y : Lane (w.pair v) → ℤ) :
    x ⬝ᵥ wordToll τ (w.pair v) l *ᵥ y =
    (x ∘ fst w v) ⬝ᵥ wordToll τ w (l ∘ Sum.inl) *ᵥ (y ∘ fst w v) +
    (x ∘ snd w v) ⬝ᵥ wordToll τ v (l ∘ Sum.inr) *ᵥ (y ∘ snd w v) :=
  bilinear τ (RingHom.id _) l x y

lemma split (l : (w.pair v).pos → Λ) :
    SplitRate (fst w v) (snd w v) (wordToll τ (w.pair v) l)
      (wordToll τ w (l ∘ Sum.inl)) (wordToll τ v (l ∘ Sum.inr)) where
  deg_eq p := bilinear_int τ l p p
  tw p a := by
    simp only [twist,add_zero]
    exact bilinear τ (Int.castRingHom P) l (vp p) a

lemma unit : SplitRate (fst w v) (snd w v) 1 1 1 where
  deg_eq p := by simp only [deg,one_mulVec]; exact sum (fun i => p i * p i)
  tw p a := by
    simp only [twist,add_zero,mp_one,one_mulVec]
    exact sum (fun i => vp p i * a i)

end Lane

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
