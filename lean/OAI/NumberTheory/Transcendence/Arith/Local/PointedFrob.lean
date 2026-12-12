module

public import OAI.NumberTheory.Transcendence.Arith.Local.Pointed
public import OAI.NumberTheory.Transcendence.Arith.Local.Frob

/-!
# Conjugacy and pointed Frobenius
Specify `arithFrobAt`; generation; conjugacy package allowing a change of
point above a given place.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Arith

open Local

variable {K : IntermediateField ℚ ℂ}
  {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
  {ι : qbar →+* Qpbar p} {κ : qbar →+* Qpbar q}

theorem arithFrobAt_spec (K : IntermediateField ℚ ℂ) [NumberField K]
    (ι : qbar →+* Qpbar p) : IsGeoFrobK K ι (arithFrobAt K ι)⁻¹ := by
  obtain ⟨g,hg,h⟩ := exists_geoFrobAt K ι
  rw [arithFrobAt, map_inv, inv_inv, isGeoFrobK_iff]
  refine ⟨_, ?_, rfl⟩
  exact Classical.epsilon_spec (p := fun g : localGal K ι => IsGeoFrob (g : GQp p) (resCard K ι))
    ⟨⟨g,hg⟩, h⟩

namespace Local.IsGeoFrobK

variable {g : GK K} (h : IsGeoFrobK K ι g)
include h

lemma mem_decompAt : g ∈ decompAt K ι := by
  obtain ⟨t,-,rfl⟩ := (isGeoFrobK_iff ..).mp h
  exact ⟨_,rfl⟩

lemma iff_inv_mul_mem (t : GK K) :
    IsGeoFrobK K ι t ↔ g⁻¹ * t ∈ inertiaAt K ι := by
  rw [h.iff, inertiaAt, Subgroup.mem_map]
  simp_rw [← eq_inv_mul_iff_mul_eq]
  rfl

lemma inertiaAt_iff (t : GK K) : t ∈ inertiaAt K ι ↔ IsGeoFrobK K ι (g * t) := by
  rw [h.iff_inv_mul_mem, inv_mul_cancel_left]

lemma decompAt_le [NumberField K] {H : Subgroup (GK K)} (hH : IsClosed (H : Set (GK K)))
    (hi : inertiaAt K ι ≤ H) (hg : g ∈ H) : decompAt K ι ≤ H :=
  h.range_le H hH (fun _ ht => hi ⟨_,ht,rfl⟩) hg

end Local.IsGeoFrobK

/-- Conjugation by σ from pointed data ι to κ. -/
def ConjFrob (ι : qbar →+* Qpbar p) (κ : qbar →+* Qpbar q) (σ : GK K) : Prop :=
  ∀ g, IsGeoFrobK K ι g ↔ IsGeoFrobK K κ (MulAut.conj σ g)

variable [NumberField K]

theorem exists_conjFrob (h : finPlace K ι = finPlace K κ) :
    ∃ σ : GK K, ConjFrob ι κ σ := by
  have : p = q := (resPrime_finPlace K ι).symm.trans (h ▸ resPrime_finPlace K κ)
  subst q
  exact ((finPlace_eq_iff ..).mp h.symm).isGeoFrobK

variable (K ι) in
theorem conjFrob_pointAt :
    ∃ σ : GK K, ConjFrob ι (pointAt (finPlace K ι)) σ :=
  exists_conjFrob (finPlace_pointAt _).symm

namespace ConjFrob

variable {σ : GK K} (h : ConjFrob ι κ σ)
include h

omit [NumberField K] in
lemma symm : ConjFrob κ ι σ⁻¹ := by
  intro g
  rw [h _, map_inv, MulAut.apply_inv_self]

omit [NumberField K] in
lemma arith (g : GK K) :
    IsGeoFrobK K ι g⁻¹ ↔ IsGeoFrobK K κ (MulAut.conj σ g)⁻¹ := by
  rw [h _, map_inv]

lemma inertia (t : GK K) :
    t ∈ inertiaAt K ι ↔ MulAut.conj σ t ∈ inertiaAt K κ := by
  obtain ⟨g,hg⟩ := exists_geoFrobK K ι
  rw [hg.inertiaAt_iff, h _, map_mul, ← ((h g).mp hg).inertiaAt_iff]

private lemma decomp_one_way {t : GK K} (ht : t ∈ decompAt K ι) :
    MulAut.conj σ t ∈ decompAt K κ := by
  obtain ⟨g,hg⟩ := exists_geoFrobK K ι
  refine hg.decompAt_le (H := (decompAt K κ).comap (MulAut.conj σ)) ?_ ?_ ?_ ht
  · exact (isClosed_decompAt ..).preimage ((continuous_const.mul continuous_id).mul continuous_const)
  · exact fun t ht => inertiaAt_le_decompAt K κ ((h.inertia t).mp ht)
  · exact ((h g).mp hg).mem_decompAt

lemma decomp (t : GK K) :
    t ∈ decompAt K ι ↔ MulAut.conj σ t ∈ decompAt K κ :=
  ⟨h.decomp_one_way, fun ht => by
    simpa only [map_inv, MulAut.inv_apply_self] using h.symm.decomp_one_way ht⟩


end ConjFrob

omit [NumberField K] in
private lemma normal_test (N : Subgroup (GK K)) [N.Normal]
    {A B : Subgroup (GK K)} {σ : GK K}
    (h : ∀ g, g ∈ A ↔ MulAut.conj σ g ∈ B) : A ≤ N ↔ B ≤ N := by
  have hn : ∀ g, g ∈ N ↔ MulAut.conj σ g ∈ N := by
    exact Subgroup.mem_normalizer_iff.mp (by simp [Subgroup.normalizer_eq_top])
  constructor
  · intro le g hg
    obtain ⟨t,rfl⟩ := (MulAut.conj σ).surjective g
    exact (hn _).mp (le ((h _).mpr hg))
  exact fun le g hg => (hn _).mpr (le ((h _).mp hg))

variable (ι)

lemma decompGroup_le_normal (N : Subgroup (GK K)) [N.Normal] :
    decompGroup (finPlace K ι) ≤ N ↔ decompAt K ι ≤ N := by
  obtain ⟨σ,h⟩ := conjFrob_pointAt K ι
  exact (normal_test N h.decomp).symm

lemma inertiaGroup_le_normal (N : Subgroup (GK K)) [N.Normal] :
    inertiaGroup (finPlace K ι) ≤ N ↔ inertiaAt K ι ≤ N := by
  obtain ⟨σ,h⟩ := conjFrob_pointAt K ι
  exact (normal_test N h.inertia).symm

end Arith

end OAI.NumberTheory.Transcendence
