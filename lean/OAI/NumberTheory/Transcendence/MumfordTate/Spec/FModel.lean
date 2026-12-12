module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.FChart
public import OAI.NumberTheory.Transcendence.Geo.Point.Cart
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Defs
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
import OAI.NumberTheory.Transcendence.Geo.Spread.Models
import OAI.NumberTheory.Transcendence.Geo.Limit.SNC
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

/-! # Smooth projective families of uniform dimension

Use continuity to spread finitely many over a chart.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec

open CategoryTheory AlgebraicGeometry Filter

/-- The smooth projective families taken here have some relative dimension. -/
structure UniformFamily {S : Scheme.{0}} (X : SFT S) : Prop where
  smooth : Smooth X.π
  projective : IsProjective X.π
  dim : ∃ d, ∀ x, X.π.rdim x = d

lemma UniformFamily.cart {S T : Scheme.{0}} {X : SFT S} (h : UniformFamily X)
    {Y : SFT T} {u : T ⟶ S} (g : SFT.Cart u Y X) : UniformFamily Y := by
  obtain ⟨hs,hp,d,hd⟩ := h
  exact ⟨MorphismProperty.of_isPullback (P := @Smooth) g.pb hs,
    MorphismProperty.of_isPullback (P := @IsProjective) g.pb hp,
    d, fun y => (Scheme.Hom.rdim_baseChange g.pb y).trans (hd _)⟩

variable {r : ℕ}

def Chart.Models (c : Chart r) (X : SchFT (FracPol r)) : Prop :=
  ∃ Y : SchFT c.R, UniformFamily Y ∧ Nonempty (SFT.Cart (Sp.map c.gen) X Y)

open Spread

private def U : MorphismProperty Scheme.{0} := fun _ _ f =>
  Smooth f ∧ IsProjective f ∧ ∃ d, ∀ x, f.rdim x = d

private theorem ush : Spreads U where
  eventually hf hl hp := by
    obtain ⟨hs, hp, d, hd⟩ := hp
    filter_upwards [hf.spread @Smooth hl hs, hf.spread @IsProjective hl hp,
      hf.spread_rdim hl (· = d) hs hd] with i h1 h2 h3
    exact ⟨h1, h2, d, h3⟩

local notation "M" => nonZeroDivisors (MvPolynomial (Fin r) ℚ)

private abbrev ofDenom (t : RingTower.Denom M) : Chart r :=
  ⟨t.val, nonZeroDivisors.ne_zero t.property⟩

private lemma eventually_denom (X : SchFT (FracPol r)) (h : UniformFamily X) :
    ∀ᶠ t in atTop, (ofDenom t).Models X := by
  have := ush
  filter_upwards [sft_descends (RingTower.localize M (FracPol r)).spec X (sft_fp X) U
    ⟨h.smooth,h.projective,h.dim⟩] with t ht
  obtain ⟨Y,⟨hs,hp,hd⟩,⟨e⟩⟩ := ht
  exact ⟨Y,⟨hs,hp,hd⟩,⟨((SFT.Cart.ofIso e).comp (Y.cart _)).cast (Category.id_comp _)⟩⟩

/-- Simultaneously model finitely many smooth projectives over a common open. -/
theorem Chart.exists_models {ι : Type*} [Finite ι] (X : ι → SchFT (FracPol r))
    (h : ∀ i, UniformFamily (X i)) : ∃ c : Chart r, ∀ i, c.Models (X i) := by
  obtain ⟨t,ht⟩ := (eventually_all.mpr (fun i => eventually_denom (X i) (h i))).exists
  exact ⟨_,ht⟩

end OAI.NumberTheory.Transcendence.MumfordTate.Spec
