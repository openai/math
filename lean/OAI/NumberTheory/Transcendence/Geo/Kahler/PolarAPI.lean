module

public import OAI.NumberTheory.Transcendence.Geo.Kahler.Polarizing
public import OAI.NumberTheory.Transcendence.Geo.Betti.Projective
public import OAI.NumberTheory.Transcendence.Geo.Betti.FinitePt

/-!
# Polarizing theorem API

Given would-be Weil operators on Betti cohomology, we will want a
rational class on projective space that polarizes all smooth pure-dimensional
subvarieties (`ProjectivePolarizing`). We define the property and record
auxiliary lemmas.

* Deduce rich image.
* On projective space any real degree-two class scales positively to a rational one.
* The similitude scaling relation can be tested on the projective line.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Betti

open CategoryTheory AlgebraicGeometry PSpace Module Function
open scoped ComplexOrder

variable {S : Scheme.{0}} (s : S.pt ℂ)
  {ι : Type} [Finite ι]

/-- A rational class on projective space polarizing all smooth subvarieties
with respect to given Weil operators. -/
@[expose] def ProjectivePolarizing (C : ∀ X : SFT S, ∀ i,
    cohom ℂ (X.pt s) i → cohom ℂ (X.pt s) i)
    (x : cohom ℚ ((rel ι S).pt s) 2) : Prop :=
  ∀ (X : SFT S) (e : X ⟶ rel ι S) (d : ℕ),
    Smooth X.π → (∀ y, X.π.rdim y = d) → IsClosedImmersion e.hom →
    Polarizing d (pullH ℚ (e.an s) 2 x) (C X)

lemma ProjectivePolarizing.richImage [Cell.HBFinite] {K : Type} [Field K] {σ : K →+* ℂ}
    {C : ∀ X : SchFT K, ∀ i,
      cohom ℂ (X.pt (Sp.pt σ)) i → cohom ℂ (X.pt (Sp.pt σ)) i}
    {x : cohom ℚ ((rel ι _).pt (Sp.pt σ)) 2}
    (h : ProjectivePolarizing (Sp.pt σ) C x)
    {Y Z : SchFT K} (f : Y ⟶ Z) (e : Z ⟶ rel ι _) (d : ℕ)
    (hs : Smooth Y.π) (hd : ∀ y, Y.π.rdim y = d) (he : IsClosedImmersion (f ≫ e).hom)
    (hc : ∀ z, C Y d (pullH ℂ (f.an (Sp.pt σ)) d z) =
        pullH ℂ (f.an (Sp.pt σ)) d (C Z d z)) :
    RichImage σ f d := by
  have hh := h Y (f ≫ e) d hs hd he
  rw [SFT.comp_an, pullH_comp_apply] at hh
  exact ⟨fun _ => hh.pull_top _ ⟨_,rfl⟩,
    fun hu => hh.pull_middle _ ⟨_,rfl⟩ hu (isBaseChange_extendH_pt _ _ Z _ _)
      (fun z => ⟨_,(hc z).symm⟩)⟩

namespace ProjectiveData
variable {s} [Cell.HBFinite] (h : ProjectiveData s)
include h

lemma finrank_complex (ι : Type) [Finite ι] (i : ℤ) :
    Module.finrank ℂ (cohom ℂ ((rel ι S).pt s) i) =
      if 0 ≤ i ∧ Even i ∧ i < 2 * Nat.card ι then 1 else 0 := by
  rw [(isBaseChange_extendH_pt ℚ ℂ (rel ι S) s i).finrank_eq, h.finrank]

lemma exists_rat (i : ℤ) (z : cohom ℂ ((rel ι S).pt s) i) :
    ∃ (a : ℂ) (y : cohom ℚ ((rel ι S).pt s) i), z = a • extendH ℚ ℂ _ i y := by
  have := h.finite ι i
  obtain ⟨y,hy⟩ := finrank_le_one_iff.mp
    ((h.finrank ι i).trans_le (by split <;> decide))
  let f := extendH ℚ ℂ ((rel ι S).pt s) i
  suffices z ∈ Submodule.span ℂ {f y} by
    obtain ⟨a,he⟩ := Submodule.mem_span_singleton.mp this
    exact ⟨a,y,he.symm⟩
  induction z using (isBaseChange_extendH_pt ℚ ℂ (rel ι S) s i).inductionOn with
  | tmul v =>
    obtain ⟨b,rfl⟩ := hy v
    rw [map_smul]
    exact Submodule.mem_span_singleton.mpr ⟨_, IsScalarTower.algebraMap_smul ℂ b _⟩
  | smul _ _ ih => exact Submodule.smul_mem _ _ ih
  | add _ _ ih ig => exact add_mem ih ig

lemma exists_positive_scale (i : ℤ) (z : cohom ℂ ((rel ι S).pt s) i)
    (hc : conjH _ i z = z) :
    ∃ (b : ℂ) (_ : 0 < b) (y : cohom ℚ ((rel ι S).pt s) i), b • z = extendH ℚ ℂ _ i y := by
  by_cases hz : z = 0
  · exact ⟨1,one_pos,0,by simp [hz]⟩
  obtain ⟨a,y,rfl⟩ := h.exists_rat i z
  obtain ⟨ha,hy⟩ := smul_ne_zero_iff.mp hz
  rw [map_smulₛₗ, conjH_extendH_rat] at hc
  obtain ⟨r,rfl⟩ := Complex.conj_eq_iff_real.mp (smul_left_injective ℂ hy hc)
  rcases lt_or_gt_of_ne (Complex.ofReal_ne_zero.mp ha) with hr|hr
  · exact ⟨- (r:ℂ)⁻¹, by rw [← inv_neg]; exact inv_pos.mpr (neg_pos.mpr
      ⟨hr,rfl⟩), -y, by rw [neg_smul, inv_smul_smul₀ ha, map_neg]⟩
  · exact ⟨(r:ℂ)⁻¹, inv_pos.mpr ⟨hr,rfl⟩, y, inv_smul_smul₀ ha _⟩

/-- Restriction injective in range after complexification. -/
lemma injective_complex {κ : Type} [Finite κ] (e : ι ↪ κ)
    (i : ℤ) (hi : i < 2 * Nat.card ι) :
    Injective (pullH ℂ ((relEmb S e).an s) i) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨a,y,rfl⟩ := h.exists_rat i z
  rw [map_smul, ← extendH_pullH] at hz
  rcases smul_eq_zero.mp hz with rfl | hz
  · exact zero_smul _ _
  have : y = 0 := (h.bijective e i hi).1
    ((extendH_injective ℚ ℂ _ i) (by rw [hz, map_zero, map_zero]))
  rw [this, map_zero, smul_zero]

/-- Equality on H² of projective space can be tested on restriction
to coordinate lines (vacuously if none). -/
lemma ext_projective (x y : cohom ℂ ((rel ι S).pt s) 2)
    (he : ∀ e : Fin 2 ↪ ι, pullH ℂ ((relEmb S e).an s) 2 x =
      pullH ℂ ((relEmb S e).an s) 2 y) :
    x = y := by
  by_cases hm : 2 ≤ Nat.card ι
  · cases nonempty_fintype ι
    obtain ⟨e⟩ := Embedding.nonempty_of_card_le (α := Fin 2) (β := ι)
      (by simpa [Nat.card_eq_fintype_card] using hm)
    exact h.injective_complex e 2 (by simp) (he e)
  · have := finite_pt ℂ (rel ι S) s 2
    have := (finrank_zero_iff (R := ℂ)).mp
      ((h.finrank_complex ι 2).trans (ite_eq_right (by omega)))
    exact Subsingleton.elim ..

end ProjectiveData
end OAI.NumberTheory.Transcendence.Betti
