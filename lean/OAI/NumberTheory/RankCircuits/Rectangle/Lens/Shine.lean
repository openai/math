/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Lens.Shrink
public import OAI.NumberTheory.RankCircuits.Rectangle.Lens.Common
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Carry

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096
section

variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ}

namespace Atlas
variable (A : Atlas k₀ p n b)

variable {I : Type} [Fintype I]

/-- Single earth-preserving pen representing the two local actions. -/
def Duet (s t : Stamp) (M N : Msg k₀ p I) (r : A.Rod I I) :=
  A.Note s r M ∧ A.Note t r N ∧ A.earth I ≤ r.pull (A.earth I)

def duet (s t : Stamp) (M N : Msg k₀ p I) :=
  Classical.epsilon (A.Duet s t M N)

end Atlas
end

open HX

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}

@[internal] def duet (s t : Slot) (M N : z.localMat p) : z.Pen p :=
  ★[A := z.atlas p,f := z.finite](letI := @Fintype.ofFinite _ f; A.duet s t M N)

variable {s t : Slot} {k : ℕˢ} {M N : z.localMat p}

lemma Hinge.duet {z : Boat} {M N : z.localMat p} (h : z.Hinge s t p k)
    (i : z.OkLocal M) (j : z.OkLocal N)
    (a : z.Coherent M) (b : z.Coherent N)
    (e : ∀ v σ, M v σ = N v (z.k.asHigh v k σ)) :
    z.Note s (z.duet s t M N) M ∧ z.Note t (z.duet s t M N) N ∧
      (z.duet s t M N).Sends z.earth z.earth := by
  rw [← Rod.pull_iff]
  have f := h.fit
  astd with f i j a b e
  change a₀.Duet s t M N (a₀.duet s t M N)
  unfold Atlas.duet; apply Classical.epsilon_spec

  classical
  have l (c : a₀.Chip) := Cabin.common (X := c.room s) (Y := c.room t) (k := k)
    (if y : c.Lit t then Or.inr ⟨(f.lt y).ne,f.step y⟩ else Or.inl (f.off y))
    (i c.v) (j c.v) (a c.v) (b c.v) (e c.v)
  choose r x y g using l
  exact ⟨r,x,y,g⟩

/-- Lens action (`beam`). -/
def shine (s t : Slot) (p : HPrime) (M N : z.localMat p) :=
  z.refract s t s t p (z.duet s t M N)

@[legal] theorem legal_shine : Legal z.shine := by unfold shine; legal

namespace Hinge
variable {z}

lemma shine_comm (h : z.Hinge s t p k)
    (i : z.OkLocal M) (j : z.OkLocal N)
    (a : z.Coherent M) (b : z.Coherent N)
    (e : ∀ v σ, M v σ = N v (z.k.asHigh v k σ)) :
    (z.shine s t p M N).comp (z.sightLo s t p) =
      (z.sightLo s t p).comp (z.carry s p .canon .canon M) ∧
    (z.shine s t p M N).comp (z.sightHi s t p) =
      (z.sightHi s t p).comp (z.carry t p .canon .canon N) := by
  obtain ⟨x,y,m⟩ := h.duet i j a b e
  have s₁ := x.stable .canon i (Or.inr a)
  have s₂ := y.stable .canon j (Or.inr b)
  have g := h.refract h (h.split.sends_joint m)
    ((s₁.on inf_le_left).inf (s₂.on inf_le_right))
  constructor
  · exact (g.comp h.plot_Lo).eq (h.plot_Lo.comp
      (z.cruise_note h.has h.low z.valid_canon z.valid_canon x s₁))
      (z.polaris_comm ..).symm
  · exact square_neg_hom ((g.comp h.plot_aux).eq (h.plot_aux.comp
      (z.cruise_note h.has h.high z.valid_canon z.valid_canon y s₂))
      (z.polaris_comm ..).symm)
end Hinge

end Boat
end OAI.NumberTheory.RankCircuits.Square
