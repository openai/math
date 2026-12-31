module

public import OAI.NumberTheory.Langlands.PNT.PNTDensity
public import OAI.NumberTheory.Langlands.PrimeDensity
import OAI.NumberTheory.Langlands.FinPlace.OverPrime
import OAI.NumberTheory.Langlands.PNT.HasPrimeLaw.Windows

/-!
# Density-zero exceptions

Natural density relative to the scale X/log X. Equivalence of counting
places or counting underlying rational primes. Frobenius density with
exceptions.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.Filter Asymptotics

namespace PrimeDensity

variable {F : Type} [Field F] [NumberField F] (s : Set (FinPlace F))

def exceptions (x : ℝ) : Set (FinPlace F) :=
  {v | (v.q : ℝ) ≤ x ∧ v.q = v.p.val ∧ v ∉ s}

lemma exceptions_finite (x : ℝ) : (exceptions s x).Finite :=
  ((PNT.ideals F).finite_le x).subset fun _ h => h.1


lemma exceptions_le (x : ℝ) : (exceptions s x).ncard ≤
    Module.finrank ℚ F * (FinPlace.p '' exceptions s x).ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card _ (exceptions_finite s x),
    Set.ncard_eq_toFinset_card _ ((exceptions_finite s x).image _)]
  refine Finset.card_le_mul_card_image_of_maps_to (f := FinPlace.p) ?_ _ ?_
  · simp_rw [Set.Finite.mem_toFinset]
    exact fun _ => Set.mem_image_of_mem _
  · exact fun p _ => (Finset.card_le_card (fun v hv => (v.mem_placesOver p).mpr
      (Finset.mem_filter.mp hv).2)).trans (FinPlace.card_placesOver_le F p)

lemma image_missed (x : ℝ) :
    missed {p | ∀ v : FinPlace F, v.p = p → v.q = p.val → v ∈ s} x =
      FinPlace.p '' exceptions s x := by
  ext p
  simp only [missed, exceptions, Set.mem_ofPred_eq, Set.mem_image,
    not_forall]
  constructor
  · rintro ⟨hx, v, hp, hq, hs⟩
    subst p
    exact ⟨v, ⟨hq.symm ▸ hx, hq, hs⟩, rfl⟩
  · rintro ⟨v, ⟨hx, hq, hs⟩, rfl⟩
    exact ⟨hq ▸ hx, v, rfl, hq, hs⟩

end PrimeDensity

open PrimeDensity

variable {F : Type} [Field F] [NumberField F]

lemma mem_primeDensityPlaces_iff {s : Set (FinPlace F)} :
    s ∈ primeDensityPlaces F ↔
      (fun x => ((exceptions s x).ncard : ℝ)) =o[atTop] fun x => x / Real.log x := by
  rw [← eventually_mem_set, eventually_primeDensityPlaces_iff]
  change Large {p | ∀ v : FinPlace F, v.p = p → v.q = p.val → v ∈ s} ↔ _
  simp_rw [Large, image_missed]
  constructor
  · intro h
    refine IsBigO.trans_isLittleO ?_ h
    refine .of_bound (Module.finrank ℚ F) (Eventually.of_forall fun x => ?_)
    simp
    exact_mod_cast exceptions_le s x
  · intro h
    refine IsBigO.trans_isLittleO (isBigO_of_le _ fun x => ?_) h
    simpa using Set.ncard_image_le (f := FinPlace.p) (exceptions_finite s x)

namespace PNT

private lemma theta_le {s : Set (FinPlace F)} {w : FinPlace F → ℝ}
    (hw : ∀ v, w v ≤ 1) (hz : ∀ v, w v ≠ 0 → v.q = v.p.val ∧ v ∉ s) (x : ℝ) :
    (ideals F).theta w x ≤ (exceptions s x).ncard * Real.log x := by
  rw [Set.ncard_eq_toFinset_card _ (exceptions_finite s x), Size.theta]
  rw [← Finset.sum_subset (s₁ := (exceptions_finite s x).toFinset)]
  · rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun v hv => ?_
    exact (mul_le_of_le_one_right ((ideals F).L_pos v).le (hw v)).trans
      (Real.log_le_log ((ideals F).pos v) ((Set.Finite.mem_toFinset _).mp hv).1)
  · exact fun v hv => (ideals F).mem_through.mpr ((Set.Finite.mem_toFinset _).mp hv).1
  · intro v hv hh
    by_cases h : w v = 0
    · rw [h, smul_zero]
    · exact (hh ((Set.Finite.mem_toFinset _).mpr
        ⟨(ideals F).mem_through.mp hv, hz v h⟩)).elim

open scoped Topology

namespace FrobeniusDensity

variable [FrobeniusDensity]

theorem frequently_primeDensity {U : Set (AbsGal F)}
    (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ᶠ v in primeDensityPlaces F, Hits U v := by
  obtain ⟨w, d, hd, hp, -, hb, hw⟩ := target ho hne
  intro hs
  let s := {v | ¬ Hits U v}
  have hz : ∀ v, w v ≠ 0 → v.q = v.p.val ∧ v ∉ s := fun v h =>
    ⟨(hw v h).1, not_not.mpr (hw v h).2⟩
  apply hd.not_ge
  have ht := (mem_primeDensityPlaces_iff (s := s) |>.mp hs).tendsto_div_nhds_zero
  refine le_of_tendsto_of_tendsto hp.theta_limit ht ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [smul_eq_mul, ← div_eq_inv_mul, div_div_eq_mul_div]
  exact div_le_div_of_nonneg_right (theta_le hb hz x) hx.le

theorem dense_primeDensity {s : Set (FinPlace F)}
    (hs : s ∈ primeDensityPlaces F) :
    Dense {σ : AbsGal F | ∃ v ∈ s, ∃ g, σ = g * v.loc.galMap (AbsGal.aFrob _) * g⁻¹} := by
  refine dense_iff_inter_open.mpr fun U ho hne => ?_
  obtain ⟨v, ⟨g, hg⟩, hv⟩ :=
    ((frequently_primeDensity ho hne).and_eventually (eventually_mem_set.mpr hs)).exists
  exact ⟨_, hg _ (AbsGal.degree_aFrob _), v, hv, g, rfl⟩

end FrobeniusDensity
end PNT

variable (F)

theorem primeDensityPlaces_neBot [PNT.FrobeniusDensity] :
    (primeDensityPlaces F).NeBot := by
  refine ⟨fun h => ?_⟩
  apply PNT.FrobeniusDensity.frequently_primeDensity (F := F) isOpen_univ Set.univ_nonempty
  simp [h]

theorem powerSavingPlaces_neBot [PNT.FrobeniusDensity] :
    (powerSavingPlaces F).NeBot :=
  (primeDensityPlaces_neBot F).mono primeDensityPlaces_le_powerSavingPlaces

end OAI.NumberTheory.Langlands
