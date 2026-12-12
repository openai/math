module

public import OAI.NumberTheory.Transcendence.Geo.Blowup.Chart
public import OAI.NumberTheory.Transcendence.Geo.Blowup.SNC
public import OAI.NumberTheory.Transcendence.Geo.Point.SFT

/-! # Replacing an SNC label by the exceptional divisor in a binary blowup
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry

open Scheme IdealSheafData

universe u v

variable {S : Scheme.{u}} {ι : Type v}

namespace Scheme.Hom.SNC

variable {X Y : Scheme.{u}} {f : X ⟶ S}
    {D : ι ⊕ PUnit.{u+1} → X.IdealSheafData} {p : Y ⟶ X}

lemma blowup_merge (h : f.SNC D) (i : ι)
    (hb : (D (.inl i) ⊔ D (.inr ⟨⟩)).IsBlowup p) :
    ∃ E : ι → Y.IdealSheafData, (p ≫ f).SNC E ∧
      E i = (D (.inl i) ⊔ D (.inr ⟨⟩)).comap p ∧
      ∀ j ≠ i, E j = (D (.inl j)).comap p := by
  classical
  let s : Set (ι ⊕ PUnit.{u+1}) := {.inl i, .inr ⟨⟩}
  have he : D (.inl i) ⊔ D (.inr ⟨⟩) = ⨆ k : s, D k.val := by
    apply le_antisymm
    · refine sup_le (le_iSup_of_le ⟨_, ?_⟩ le_rfl) (le_iSup_of_le ⟨_, ?_⟩ le_rfl) <;>
        simp [s]
    · refine iSup_le ?_
      rintro ⟨k, rfl|hk⟩
      · exact le_sup_left
      · cases hk
        exact le_sup_right
  let e : ι → Option {k // k ∉ s} := fun j =>
    if hj : j = i then none else some ⟨.inl j, by simp [s,hj]⟩
  have einj : Function.Injective e := by
    intro j k
    by_cases hj : j = i <;> by_cases hk : k = i <;> simp [e,hj,hk]
  refine ⟨_, (hb.snc_stratum h s he).restrict einj, ?_, fun j hj => ?_⟩
  · simp [e]
  · simp [e,hj]

end Scheme.Hom.SNC

namespace SFT

lemma exists_affine_blowup_merge [IsAffine S] (X : SFT S) [IsAffine X.X]
    {D : ι ⊕ PUnit.{u+1} → X.X.IdealSheafData} (h : X.π.SNC D)
    {a : Γ(X.X, ⊤)} (ha : (D (.inr ⟨⟩)).HasGenerator a) (i : ι) :
    ∃ (Y : SFT S) (p : Y ⟶ X) (E : ι → Y.X.IdealSheafData),
      (D (.inl i) ⊔ D (.inr ⟨⟩)).IsBlowupChart (D (.inr ⟨⟩)) p.hom ∧
      IsAffine Y.X ∧ Y.π.SNC E ∧
      E i = (D (.inr ⟨⟩)).comap p.hom ∧
      ∀ j ≠ i, E j = (D (.inl j)).comap p.hom := by
  obtain ⟨B,q,hq⟩ := (D (.inl i) ⊔ D (.inr ⟨⟩)).exists_isBlowup
  obtain ⟨E,g,e,hE⟩ := h.blowup_merge i hq
  let U := hq.chart le_sup_right
  have aff : IsAffine U.toScheme := hq.isAffineOpen_chart le_sup_right ha
  have sn := g.precomp U.ι
  rw [← Category.assoc] at sn
  let p := U.ι ≫ q
  have : Smooth (p ≫ X.π) := sn.smooth
  have : IsSFT (p ≫ X.π) := { }
  let Y : SFT S := ⟨_, p ≫ X.π⟩
  have hc := hq.isBlowupChart le_sup_right
  refine ⟨Y, ⟨p,rfl⟩, _, hc, aff, sn, ?_, fun j hj => ?_⟩
  · rw [e, ← comap_comp]
    exact hc.eq
  · rw [hE j hj, ← comap_comp]

end SFT

end AlgebraicGeometry
