module

public import OAI.NumberTheory.Langlands.LatticeModifications.Manifest
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Registry

/-!
# Toll bridge — the Lag criterion

The sticker-sale hypothesis activates analytic claims.
`Wharf.TollLaw` combines static particulars:

* a `Port`: the booth and label bounds it sells over, admissible
  sampling depths and necessary honesty constraints;
* a `Wharf`: how a particular surface registers the stickers, and
  which region of its sky represents the pole of a bill;
* a pair of stickers and the price rate.

Only need to pay when the bill's representative beats
both the baseline sticker and the floor. Pole price includes
the sampler's slope lag; `μ` allows a uniform markdown.

The criterion itself doesn't refer to expenses. Later it is used to
clear stickers by buying a whole dispatch or a specific portion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign

open Filter Topology Set

variable {I : Type*} {S : I → Type*} {U : UFrame I}
  {X D : Type} {A : Type*}

open Sampling

variable {J F : Type} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
  {G : Plaques J D}


structure Port (G : Plaques J D) (X F : Type) where
  booth : Booth G X
  bounded : Set D → Prop
  depth : ℝ → Prop
  honest : Bill X D F → Prop

variable [SMul J X]

/-- All sampler considerations. -/
structure Port.Cleared (p : Port G X F) (μ ξ c d j : ℝ)
    (M : DispatchList X D F) : Prop where
  ξ_pos : 0 < ξ
  ξ_le : ξ ≤ μ
  low : μ⁻¹ ≤ c
  lt : c < d
  c_depth : p.depth c
  d_depth : p.depth d
  j_pos : 0 < j
  dispatch : Dispatch p.booth p.bounded ξ c d j M
  safe i : Safe p.booth c (M i).sel (M i).x
  sel i : (M i).sel.Nonempty
  honest i : p.honest (M i)

variable {p : Port G X F} {h g : D → X → ℝ} {t ε ε' μ ν ξ c d j R : ℝ}
  {M : DispatchList X D F}

lemma Port.Cleared.μ_pos (cM : p.Cleared μ ξ c d j M) : 0 < μ :=
  cM.ξ_pos.trans_le cM.ξ_le

lemma Port.Cleared.c_pos (cM : p.Cleared μ ξ c d j M) : 0 < c :=
  (inv_pos.mpr cM.μ_pos).trans_le cM.low

lemma Port.Cleared.weaken (cM : p.Cleared μ ξ c d j M) (l : μ ≤ ν) :
    p.Cleared ν ξ c d j M :=
  { cM with
    ξ_le := cM.ξ_le.trans l
    low := (inv_anti₀ cM.μ_pos l).trans cM.low }

variable [Preorder A]

structure Wharf (_P : Surface (U.Sky S) A) (X D F : Type) where
  registry : Registry S X D
  pole : Bill X D F → ℝ → Set (U.Sky S)

namespace Wharf

variable {P : Surface (U.Sky S) A} (W : Wharf P X D F)

/-- Payment at each activated bill, including slope lag. -/
def Pays (h g : D → X → ℝ) (a : A) (t μ j R : ℝ) (b : Bill X D F) :=
  ∀ z ∈ b.sel, max (g z b.x) 0 < h z b.x →
    P.Covers a (W.pole b R) (fun _ => h z b.x - μ + t * j * R)

def Tuned (p : Port G X F) (h g : D → X → ℝ) (t ε μ : ℝ) :=
  ∀ ξ c d j M, p.Cleared μ ξ c d j M →
    ∀ R, d ≤ R → ∀ a, W.registry.Strikes P a g →
    (∀ i, W.Pays h g a t μ j R (M i)) →
    W.registry.Strikes P a (fun z x => h z x - ε)

/-- Lag criterion black box. -/
def TollLaw (p : Port G X F) (h g : D → X → ℝ) (t : ℝ) :=
  ∀ ε > 0, ∃ μ > 0, W.Tuned p h g t ε μ

variable {W}

lemma Pays.weaken {a b} (e : W.Pays h g a t μ j R b) (l : μ ≤ ν) :
    W.Pays h g a t ν j R b :=
  fun _ hz act => (e _ hz act).down (fun _ _ => add_le_add (sub_le_sub le_rfl l) le_rfl)

lemma Tuned.weaken (ht : W.Tuned p h g t ε μ) (e : ε ≤ ε') (l : ν ≤ μ) :
    W.Tuned p h g t ε' ν :=
  fun _ _ _ _ _ cM _ r _ s pay =>
    (ht _ _ _ _ _ (cM.weaken l) _ r _ s (fun i => (pay i).weaken l)).down
      (fun _ _ => sub_le_sub le_rfl e)

lemma TollLaw.evt (law : W.TollLaw p h g t) (he : 0 < ε) :
    ∀ᶠ μ in 𝓝[>] 0, W.Tuned p h g t ε μ := by

  obtain ⟨ν,pv,tv⟩ := law ε he
  exact mem_of_superset (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds pv)) fun _ l => tv.weaken le_rfl l

end Wharf
end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
