module

public import OAI.NumberTheory.Vojta.Unbounded.RamificationMean
public import OAI.NumberTheory.Vojta.Unbounded.RadicalProperties

/-!
## Radical in field extensions

The radical can only decrease in a larger ambient field, as in the proof
of C (e.g. lines 5315–5321). But after adding relative ramification
`charge` (over a fixed base), it can only increase. We use the latter in
the proof of B to reduce to a bounded relative field degree, exactly as
for reduced boundary counts in the proof of A.
-/

public section
namespace OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian OAI.NumberTheory.Transcendence.Arith Gauge

variable {ι M E : Type} [Field M] [NumberField M] [Field E] [NumberField E]

lemma hasMean_localRad [Finite ι] {a : ι → M} (ha : ∀ i, a i ≠ 0) :
    HasMean (localRad a) (radical a) :=
  ⟨localRad_fin ha, (radical_eq_mean a).symm⟩

lemma localRad_map_le (j : M →+* E) (a : ι → M) (w : Place E) :
    localRad (fun i => j (a i)) w ≤ localRad a (w.comap j) := by
  classical
  simp only [localRad, Place.abv_comap]
  split
  · exact le_rfl
  · exact step_comap_ge M j w

lemma radical_map_le [Finite ι] (j : M →+* E) {a : ι → M} (ha : ∀ i, a i ≠ 0) :
    radical (fun i => j (a i)) ≤ radical a :=
  (hasMean_localRad (fun i => (map_ne_zero j).mpr (ha i))).le
    (OAI.NumberTheory.ABC.hasMean_comap j (hasMean_localRad ha)) (localRad_map_le j a)

variable [Algebra M E]

lemma localRad_comap_le (a : ι → M) (w : Place E) :
    localRad a (w.comap (algebraMap M E)) ≤
      localRad (fun i => algebraMap M E (a i)) w + localCharge M w := by
  classical
  simp only [localRad, Place.abv_comap]
  split
  · exact le_add_of_nonneg_right (localCharge_nonneg M w)
  · rw [localCharge, add_sub_cancel]

lemma radical_add_charge_le [Finite ι] (F E : Type) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F M] [Algebra M E] [Algebra F E] [IsScalarTower F M E]
    {a : ι → M} (ha : ∀ i, a i ≠ 0) :
    radical a + charge F M ≤ radical (fun i => algebraMap M E (a i)) + charge F E :=
  add_charge_le F M E (hasMean_localRad ha)
    (hasMean_localRad (fun i => (map_ne_zero _).mpr (ha i))) (localRad_comap_le a)

end OAI.NumberTheory.Vojta.Unbounded
