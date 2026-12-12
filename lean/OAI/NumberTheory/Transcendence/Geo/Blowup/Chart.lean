module

public import OAI.NumberTheory.Transcendence.Geo.Blowup.Construction
public import OAI.NumberTheory.Transcendence.Geo.Ideal.HasGenerator

/-! # Blowup charts (and affineness for a principal subideal)
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

open OAI.NumberTheory.Transcendence.TerminalAtlas

variable {X Y Z : Scheme.{u}} {I J : X.IdealSheafData} {p : Y ⟶ X}

/-- A chart in the blowup of I, where J generates. -/
structure IsBlowupChart (I J : X.IdealSheafData) (p : Y ⟶ X) : Prop where
  le : J ≤ I
  final : Final (chartCondition le) p

lemma IsBlowup.isBlowupChart (h : I.IsBlowup p) (hle : J ≤ I) :
    I.IsBlowupChart J ((h.chart hle).ι ≫ p) :=
  ⟨hle, h.final.restrict le_top⟩

lemma IsBlowup.isAffineOpen_chart (h : I.IsBlowup p) (hle : J ≤ I)
    [IsAffine X] {a : Γ(X, ⊤)} (ha : J.HasGenerator a) :
    IsAffineOpen (h.chart hle) := by
  obtain ⟨U,hU,e⟩ := h.exists_affine_chart a (hle _ ha.mem_ideal)
  have : h.chart hle = U := by
    ext y
    change y ∈ h.chart hle ↔ y ∈ U
    rw [h.mem_chart, e, (ha.comap p) y]
  exact this.symm ▸ hU

namespace IsBlowupChart

variable (h : I.IsBlowupChart J p)
include h

lemma isCartier : (I.comap p).IsCartier := h.final.good

lemma eq : I.comap p = J.comap p :=
  le_antisymm ((le_iff_stalk _ _).mpr h.final.holds) (comap_mono p h.le)

lemma universal (f : Z ⟶ X) (he : I.comap f = J.comap f)
    (hc : (J.comap f).IsCartier) : ∃! g, g ≫ p = f :=
  h.final.lift f (show (I.comap f).IsCartier from he.symm ▸ hc) (stalk_mono he.le)

lemma unique {f : Z ⟶ X} (hc : (I.comap f).IsCartier)
    {g g' : Z ⟶ Y} (hg : g ≫ p = f) (hg' : g' ≫ p = f) : g = g' :=
  h.final.unique hc hg hg'

/-- Cartesian off the support of J. -/
lemma isPullback_off (f : Z ⟶ X) (hf : ∀ z, f z ∉ J.support) :
    ∃ g, IsPullback g (𝟙 Z) p f := by
  have t : J.comap f = ⊤ := by
    rw [← support_eq_bot_iff, support_comap, ← le_bot_iff]
    exact fun z hz => (hf z hz).elim
  have e : I.comap f = ⊤ := top_unique (t.ge.trans (comap_mono f h.le))
  obtain ⟨g, hg, -⟩ := h.universal f (e.trans t.symm) (t.symm ▸ isCartier_top)
  refine ⟨g, .mk' (hg.trans (Category.id_comp _).symm)
    (fun _ _ _ _ h₂ => (cancel_mono _).mp h₂) (fun _ a b w => ⟨b,?_,Category.comp_id _⟩)⟩
  refine h.unique ?_ ?_ w
  · rw [comap_comp, e, comap_top]
    exact isCartier_top
  · rw [Category.assoc, show g ≫ p = f from hg]

end IsBlowupChart

end AlgebraicGeometry.Scheme.IdealSheafData
