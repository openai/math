module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chorus
public import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Rep
import OAI.NumberTheory.Langlands.FRep.FRepOp
import OAI.NumberTheory.Langlands.FRep.ScalarOp

/-!
# Rows for a weighted trace
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Rows

variable {K L G I : Type} [NormedField K] [Field L] [Group G]
  [TopologicalSpace G] [Fintype I]

/-- Rows realizing the weighted trace of `c`, scaled by `γ`, over `K`. -/
structure For (R : Rows G K) (c : Chorus L G I) (j : K →+* L) (γ : L) : Prop where
  coeff (g : G) : j (R.coeff g) = γ * c.char g
  model : ∃ Y : I → FRep K G, (∀ i, ((Y i).map j).Iso (c.V i)) ∧ Nonempty (R.Realization Y)

variable {R : Rows G K} {c : Chorus L G I} {j : K →+* L} {γ : L}

theorem For.iso (h : R.For c j γ) :
    (R.rep.map j).Iso c.translations := by
  obtain ⟨Y, hy, ⟨e⟩⟩ := h.model
  refine (e.iso_rep.map j).trans ((FRep.map_pi_iso ..).trans (.pi fun i => ?_))
  refine (FRep.map_copies_iso ..).trans ?_
  rw [← (hy i).dim, (Y i).dim_map]
  exact FRep.Iso.pi (fun _ => hy i)

theorem For.iso_single {X : FRep L G} (h : R.For (Chorus.single X) j γ) :
    (R.rep.map j).Iso (X.copies X.dim) :=
  h.iso.trans ⟨.mk (LinearEquiv.piUnique L (fun _ : Unit => X.copies X.dim)) (fun _ => rfl)⟩

theorem For.ne_zero (h : R.For c j γ) : γ ≠ 0 := by
  rintro rfl
  obtain ⟨g, hg⟩ := R.exists_norm_coeff
  have : R.coeff g = 0 := j.injective (by rw [map_zero, h.coeff, zero_mul])
  rw [this, norm_zero] at hg
  exact zero_ne_one hg

end OAI.NumberTheory.Langlands.WeightMonodromy.Rows
