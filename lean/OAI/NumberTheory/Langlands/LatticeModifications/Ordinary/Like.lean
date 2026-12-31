module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ordinary.Defs

/-! Era races only depend on tier sections modulo the year filter. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Ordinary

open Filter

variable {I : Type*} {U : UFrame I} {X : I → Type*}

def Like (U : UFrame I) (t s : ∀ i, ℕ → Set (X i)) : Prop :=
  ∀ n, ∀ᶠ i in U.f, t i n = s i n

namespace Like

variable {t s : ∀ i, ℕ → Set (X i)} (h : Like U t s)
include h

lemma symm : Like U s t := fun n => (h n).mono fun _ h => h.symm

variable [∀ i, Lattice (X i)] [∀ i, Ranked (X i)]
variable {p d : I → ℝ} {r : ℝ} {x : ∀ i, X i}

lemma hits (w : Hits U p t x) : Hits U p s x :=
  fun n δ hd => ((h n).and (w n δ hd)).mono fun _ m => m.1 ▸ m.2

lemma valid (w : Valid U p d r t x) : Valid U p d r s x :=
  ⟨w.fits,h.hits w.hits⟩

variable [∀ i, OrderBot (X i)]

lemma upper (w : Upper U p d r t) : Upper U p d r s := by
  intro n B b δ hd
  filter_upwards [h n,w n B b δ hd] with i e wi
  rwa [← e]

lemma lower (w : Lower U p d r t) : Lower U p d r s := by
  intro δ hd
  obtain ⟨n,B,b,w⟩ := w δ hd
  refine ⟨n,B,b,?_⟩
  filter_upwards [h n,w] with i e wi
  rwa [← e]

end Like
end OAI.NumberTheory.Langlands.LatticeModifications.Ordinary
