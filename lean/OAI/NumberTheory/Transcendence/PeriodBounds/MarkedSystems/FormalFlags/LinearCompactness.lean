module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.ModuleFlag
import OAI.NumberTheory.Transcendence.Shared.FilterAverage

/-!
# Linear compactness for power series module tests

Adapting OAI.NumberTheory.Transcendence.IteratedPeriods.Compile (`avg` etc., there over ℂ, in turn
adapted from OAI.NumberTheory.Transcendence.Schanuel.Osculation.Knots). Reuses Shared.FilterAverage.
Rather than passing to the limit in an explicit finite system behind
each test as there, use an arbitrary submodule and factor through
some generating set. The lattice module is Noetherian.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags

open Matrix
open scoped PowerSeries LaurentSeries

open Filter PowerSeries

variable {ι : Type*} {K m n : Type} [Field K] (l : Filter ι) [l.NeBot]

private def avg : (ι → K⟦X⟧) →ₗ[K⟦X⟧] K⟦X⟧ where
  toFun x := PowerSeries.mk fun j => filterAverage l K (fun i => coeff j (x i))
  map_add' x y := by
    ext j
    simp only [coeff_mk, map_add, Pi.add_apply]
    rw [← map_add]
    rfl
  map_smul' b x := by
    ext j
    simp only [RingHom.id_apply, coeff_mk, Pi.smul_apply, smul_eq_mul, coeff_mul]
    simp_rw [← smul_eq_mul (α := K), ← map_smul]
    rw [← map_sum]
    congr 1; ext; simp

def blot (u : ι → m → K⟦X⟧) : m → K⟦X⟧ :=
  fun r => avg l (fun i => u i r)

private lemma coeff_blot (u : ι → m → K⟦X⟧) (j r) :
    coeff j (blot l u r) = filterAverage l K (fun i => coeff j (u i r)) :=
  coeff_mk j (fun j => filterAverage l K (fun i => coeff j (u i r)))

lemma blot_congr {u v : ι → m → K⟦X⟧} (h : u =ᶠ[l] v) :
    blot l u = blot l v := by
  ext r j
  rw [coeff_blot, coeff_blot]
  apply filterAverage_congr
  filter_upwards [h] with i hi
  rw [hi]

lemma center_blot (u : ι → m → K⟦X⟧) (w : m → K)
    (h : ∀ᶠ i in l, centerCoord (u i) = w) :
    centerCoord (blot l u) = w := by
  funext r
  change coeff 0 (blot l u r) = _
  rw [coeff_blot]
  exact filterAverage_eq l _ (h.mono fun _ e => congrFun e r)

lemma blot_mulVec [Fintype m] (A : Matrix n m K⟦X⟧) (u : ι → m → K⟦X⟧) :
    blot l (fun i => A *ᵥ u i) = A *ᵥ blot l u := by
  funext r
  change avg l (fun i => ∑ a, A r a * u i a) = ∑ a, A r a • avg l (fun i => u i a)
  simp_rw [← map_smul, ← map_sum]
  congr 1; ext i : 1
  rw [Finset.sum_apply]
  rfl

lemma blot_mem [Finite m] (S : Submodule K⟦X⟧ (m → K⟦X⟧)) (u : ι → m → K⟦X⟧)
    (h : ∀ᶠ i in l, u i ∈ S) :
    blot l u ∈ S := by
  obtain ⟨t,p,s⟩ := Module.Finite.exists_fin' K⟦X⟧ S
  have e (i) (hi : u i ∈ S) : ∃ v, u i = (p v).val := by
    obtain ⟨v,hv⟩ := s ⟨_,hi⟩
    exact ⟨v, by rw [hv]⟩
  choose! v hv using e
  have g : u =ᶠ[l] fun i => (S.subtype.comp p).toMatrix' *ᵥ v i := by
    filter_upwards [h] with i hi
    rw [LinearMap.toMatrix'_mulVec]
    exact hv i hi
  rw [blot_congr l g, blot_mulVec, LinearMap.toMatrix'_mulVec]
  exact (p _).property

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags
