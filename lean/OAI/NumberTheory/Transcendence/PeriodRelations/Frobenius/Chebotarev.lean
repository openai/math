module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.Density
public import OAI.NumberTheory.Transcendence.Arith.Local.Pointed
import OAI.NumberTheory.Transcendence.Arith.Local.Frob

/-!
# Natural Chebotarev: interface
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius

open Arith Arith.Local Filter

variable {K : IntermediateField ℚ ℂ} [NumberField K]

def Frobs (v : FinPlace K) : Set (GK K) :=
  {σ | ∃ p : Nat.Primes, ∃ ι : qbar →+* Qpbar p, finPlace K ι = v ∧ IsGeoFrobK K ι σ}

lemma frobs_nonempty (v : FinPlace K) : (Frobs v).Nonempty :=
  let ⟨σ, hσ⟩ := exists_geoFrobK K (pointAt v)
  ⟨σ, v.resPrime, pointAt v, finPlace_pointAt _, hσ⟩

/-- Conjugacy-invariance. -/
def ClassSet {G : Type*} [Group G] (s : Set G) :=
  ∀ (a : G) ⦃x⦄, x ∈ s → a * x * a⁻¹ ∈ s

section
variable {G : Type*} [Group G] {s : Set G}

lemma ClassSet.iff (h : ClassSet s) (a x) :
    a * x * a⁻¹ ∈ s ↔ x ∈ s := by
  constructor
  · intro hx; simpa [← mul_assoc] using h a⁻¹ hx
  · exact fun hx => h _ hx

lemma ClassSet.compl (h : ClassSet s) : ClassSet sᶜ :=
  fun a x hx => mt (h.iff a x).mp hx
end

lemma classSet_frobs (v : FinPlace K) : ClassSet (Frobs v) := by
  rintro a σ ⟨p, ι, he, hσ⟩
  refine ⟨p, ι.comp (a⁻¹).val.toRingHom,
    ((finPlace_eq_iff ..).mpr (samePlace_pre ι a⁻¹).symm).trans he, ?_⟩
  rw [isGeoFrobK_pre K ι a⁻¹]
  simpa [← mul_assoc] using hσ

/-- Natural density for finite quotients, conjugacy-invariant tests. -/
class Chebot : Prop where
  exists_density {K : IntermediateField ℚ ℂ} [NumberField K]
      {G : Type} [Group G] [Finite G]
      (q : GK K →* G) (surj : Function.Surjective q)
      (ho : IsOpen (q.ker : Set (GK K))) {s : Set G} (hs : ClassSet s) :
    PlaceDensity {v | ∃ σ ∈ Frobs v, q σ ∈ s} (s.ncard / (Nat.card G : ℝ))
  degree (K : IntermediateField ℚ ℂ) [NumberField K] :
    ∀ᶠ v in fullPlaces K, v.f = 1
  tendsto_resPrime (K : IntermediateField ℚ ℂ) [NumberField K] :
    Tendsto FinPlace.resPrime (fullPlaces K) fullPrimes

lemma one_sub_compl {G : Type*} [Nonempty G] [Finite G] (s : Set G) :
    (1 : ℝ) - sᶜ.ncard / Nat.card G = s.ncard / Nat.card G := by
  have hp : (Nat.card G : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [sub_eq_iff_eq_add, ← add_div, ← Nat.cast_add, Set.ncard_add_ncard_compl, div_self hp]

namespace Chebot

variable [Chebot] {G : Type} [Group G] [Finite G]
variable (q : GK K →* G) (surj : Function.Surjective q)
  (ho : IsOpen (q.ker : Set (GK K))) {s : Set G}

include surj ho

lemma forall_density (hs : ClassSet s) :
    PlaceDensity {v | ∀ σ ∈ Frobs v, q σ ∈ s} (s.ncard / (Nat.card G : ℝ)) := by
  simpa [one_sub_compl, Set.compl_ofPred] using (exists_density q surj ho hs.compl).compl

lemma frequently_lift (g : G) :
    ∃ᶠ v in fullPlaces K, ∃ σ ∈ Frobs v, q σ = g := by
  let s := {x | ∃ a, a * x * a⁻¹ = g}
  have hs : ClassSet s := by
    rintro a x ⟨b, hb⟩
    exact ⟨b * a⁻¹, by simpa [← mul_assoc] using hb⟩
  have hn : 0 < s.ncard := (Set.ncard_pos s.toFinite).mpr ⟨g, 1, by simp⟩
  have : 0 < Nat.card G := Nat.card_pos
  refine ((exists_density q surj ho hs).frequently (by positivity)).mono ?_
  rintro v ⟨σ, hσ, a, ha⟩
  obtain ⟨τ, rfl⟩ := surj a
  exact ⟨_, classSet_frobs v τ hσ, by rwa [map_mul, map_mul, map_inv]⟩

end Chebot

end OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius
