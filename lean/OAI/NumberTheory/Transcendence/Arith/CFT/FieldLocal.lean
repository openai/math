module

public import OAI.NumberTheory.Transcendence.Arith.CFT.Field
public import OAI.NumberTheory.Transcendence.Arith.CFT.GalLocal
public import OAI.NumberTheory.Transcendence.Arith.Place.RelativeLemmas
import OAI.NumberTheory.Transcendence.Arith.Place.LocalGlobal
import OAI.NumberTheory.Transcendence.Arith.Local.Frob

/-!
# Composition of pointed primes and relative Galois theory

For an inclusion of number fields, relate the finite indices in
the pointed decomposition/inertia groups to relative local field
degrees and ramification indices. For Galois inclusions identify
the image of the decomposition group with the stabilizer.

Apply to kernel fields to compute the split and unramified places.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Local


variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
variable (h : K ≤ L) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)

lemma Local.relIndex_localGal :
    (localGal L ι).relIndex (localGal K ι) = (finPlace L ι).place.relDeg (inc h) := by
  apply mul_right_cancel₀ (finPlace K ι).deg_pos.ne'
  have hind := Subgroup.relIndex_mul_index (localGal_antitone ι h)
  rw [index_localGal, index_localGal, finrank_localField, finrank_localField] at hind
  rw [hind, mul_comm]
  exact Place.deg_eq (FinPlace.over (comap_finPlace ι h))

lemma Local.relIndex_localInertia_eq :
    (localInertia L ι).relIndex (localInertia K ι) = (finPlace L ι).relE (inc h) := by
  apply mul_right_cancel₀ (finPlace K ι).e_pos.ne'
  rw [relIndex_localInertia_of_le ι h, mul_comm]
  exact FinPlace.e_eq (comap_finPlace ι h)

lemma relIndex_GKrel_decompAt :
    (GKrel K L).relIndex (decompAt K ι) = (finPlace L ι).place.relDeg (inc h) := by
  rw [decompAt, ← Subgroup.index_comap]
  exact relIndex_localGal h ι

lemma relIndex_GKrel_inertiaAt :
    (GKrel K L).relIndex (inertiaAt K ι) = (finPlace L ι).relE (inc h) := by
  rw [inertiaAt, ← Subgroup.relIndex_comap]
  change Subgroup.relIndex ((localGal L ι).comap (localGal K ι).subtype) _ = _
  rw [Subgroup.relIndex_comap, Subgroup.subgroupOf_map_subtype, ← Subgroup.inf_relIndex_left]
  rw [inf_assoc, inf_eq_right.mpr (localGal_antitone ι h)]
  exact relIndex_localInertia_eq h ι

lemma decompAt_le_GKrel_iff :
    decompAt K ι ≤ GKrel K L ↔ (finPlace L ι).place.relDeg (inc h) = 1 := by
  rw [← Subgroup.relIndex_eq_one, relIndex_GKrel_decompAt h]

lemma inertiaAt_le_GKrel_iff :
    inertiaAt K ι ≤ GKrel K L ↔ (finPlace L ι).relE (inc h) = 1 := by
  rw [← Subgroup.relIndex_eq_one, relIndex_GKrel_inertiaAt h]

variable [(GKrel K L).Normal]

lemma card_map_restrictRel_decompAt :
    Nat.card ((decompAt K ι).map (restrictRel h)) = (finPlace L ι).place.relDeg (inc h) := by
  rw [← Subgroup.relIndex_ker, ker_restrictRel, relIndex_GKrel_decompAt h]

lemma card_map_restrictRel_inertiaAt :
    Nat.card ((inertiaAt K ι).map (restrictRel h)) = (finPlace L ι).relE (inc h) := by
  rw [← Subgroup.relIndex_ker, ker_restrictRel, relIndex_GKrel_inertiaAt h]

lemma map_restrictRel_decompAt :
    letI := incAlg h
    (decompAt K ι).map (restrictRel h) = MulAction.stabilizer Gal(L/K) (finPlace L ι).place := by
  let := incAlg h
  have : IsGalois K L := galoisRel h
  apply Subgroup.eq_of_le_of_card_ge
  · rintro _ ⟨σ, hσ, rfl⟩
    rw [MulAction.mem_stabilizer_iff, Place.smul_eq_iff]
    apply Place.ext
    intro x
    rw [Place.abv_comap]
    change (finPlace L ι).abv (restrictRel h σ x) = (finPlace L ι).abv x
    rw [abv_finPlace, abv_finPlace]
    change ‖ι (inclAlg L (restrictRel h σ x))‖ = _
    rw [inclAlg_restrictRel]
    exact (mem_range_resK ..).mp hσ _
  · rw [Place.card_stabilizer, card_map_restrictRel_decompAt]
    exact le_rfl

variable {v : FinPlace K} {w : FinPlace L}

lemma relIndex_GKrel_decompGroup (hw : w.comap (inc h) = v) :
    (GKrel K L).relIndex (decompGroup v) = w.place.relDeg (inc h) := by
  let := incAlg h
  have : IsGalois K L := galoisRel h
  rw [decompGroup, relIndex_GKrel_decompAt h]
  exact Place.relDeg_eq (FinPlace.over (((comap_finPlace _ h).trans
    (finPlace_pointAt v)).trans hw.symm))

lemma relIndex_GKrel_inertiaGroup (hw : w.comap (inc h) = v) :
    (GKrel K L).relIndex (inertiaGroup v) = w.relE (inc h) := by
  let := incAlg h
  have : IsGalois K L := galoisRel h
  rw [inertiaGroup, relIndex_GKrel_inertiaAt h]
  obtain ⟨σ, hσ⟩ := FinPlace.exists_smul (K := K)
    (((comap_finPlace _ h).trans (finPlace_pointAt v)).trans hw.symm)
  rw [← hσ]
  exact (FinPlace.relE_smul ..).symm

lemma decompGroup_le_GKrel_iff (hw : w.comap (inc h) = v) :
    decompGroup v ≤ GKrel K L ↔ w.place.relDeg (inc h) = 1 := by
  rw [← Subgroup.relIndex_eq_one, relIndex_GKrel_decompGroup h hw]

lemma inertiaGroup_le_GKrel_iff (hw : w.comap (inc h) = v) :
    inertiaGroup v ≤ GKrel K L ↔ w.relE (inc h) = 1 := by
  rw [← Subgroup.relIndex_eq_one, relIndex_GKrel_inertiaGroup h hw]

end OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Transcendence.Arith.CFT.Char


variable {K : IntermediateField ℚ ℂ} [NumberField K] (χ : GalChar K)
    {v : FinPlace K} {w : FinPlace χ.H}

lemma split_iff_relDeg (hw : w.comap (algebraMap K χ.H) = v) :
    χ.Split v ↔ w.place.relDeg (algebraMap K χ.H) = 1 := by
  rw [Split, ← χ.GKrel_H]
  exact decompGroup_le_GKrel_iff χ.le_H hw

lemma isUnramified_iff_relE (hw : w.comap (algebraMap K χ.H) = v) :
    χ.IsUnramified v ↔ w.relE (algebraMap K χ.H) = 1 := by
  rw [IsUnramified, ← χ.GKrel_H]
  exact inertiaGroup_le_GKrel_iff χ.le_H hw

lemma split_iff_stabilizer (hw : w.comap (algebraMap K χ.H) = v) :
    χ.Split v ↔ MulAction.stabilizer Gal(χ.H/K) w.place = ⊥ := by
  rw [split_iff_relDeg χ hw, ← Place.card_stabilizer]
  exact Subgroup.card_eq_one

lemma split_iff_free (hw : w.comap (algebraMap K χ.H) = v) :
    χ.Split v ↔ ∀ g : Gal(χ.H/K), g • w = w → g = 1 := by
  rw [split_iff_stabilizer χ hw, Subgroup.eq_bot_iff_forall]
  apply forall_congr'
  intro g
  rw [MulAction.mem_stabilizer_iff]
  change Place.fin (g • w) = Place.fin w → _ ↔ _
  rw [Place.fin.injEq]

variable {χ}

lemma IsUnramified.relE (h : χ.IsUnramified v) (hw : w.comap (algebraMap K χ.H) = v) :
    w.relE (algebraMap K χ.H) = 1 :=
  (χ.isUnramified_iff_relE hw).mp h

namespace Split

variable (h : χ.Split v) (hw : w.comap (algebraMap K χ.H) = v)

include h hw

lemma relDeg : w.place.relDeg (algebraMap K χ.H) = 1 :=
  (χ.split_iff_relDeg hw).mp h

lemma relE : w.relE (algebraMap K χ.H) = 1 :=
  h.isUnramified.relE hw

lemma relF : w.relF (algebraMap K χ.H) = 1 := by
  have hd := h.relDeg hw
  rw [FinPlace.relDeg_fin, h.relE hw, one_mul] at hd
  exact hd

lemma stabilizer : MulAction.stabilizer Gal(χ.H/K) w.place = ⊥ :=
  (χ.split_iff_stabilizer hw).mp h

lemma free {g : Gal(χ.H/K)} (hg : g • w = w) : g = 1 :=
  (χ.split_iff_free hw).mp h g hg

lemma mapUnits_normMap (x : w.place.Completionˣ) :
    Place.mapUnits (FinPlace.over hw) (Place.normMap (FinPlace.over hw) x) = x := by
  rw [Place.mapUnits_normMap, Finset.prod_eq_single 1]
  · exact Place.mapUnits_id ..
  · intro g _ hg
    exact (hg (Subtype.ext ((h.stabilizer hw).le g.property))).elim
  · simp

end Split
end OAI.NumberTheory.Transcendence.Arith.CFT.Char
