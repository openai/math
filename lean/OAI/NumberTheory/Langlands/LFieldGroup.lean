module

public import OAI.NumberTheory.Langlands.GField
public import OAI.NumberTheory.Langlands.LField.Closure
import OAI.NumberTheory.Langlands.ClosureHom.Correspondence

/-!
# Located fields and open subgroups

`LField.U` and `LField.fixed` are inverse. Galois fields match normal subgroups.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LField

lemma U_surjective : Function.Surjective U := by
  intro H
  obtain ⟨K, inst, ι, hi, hu⟩ := ClosureHom.exists_range H
  let := ι.base.toAlgebra
  have : Module.Finite ℚ K := hi
  have := NumberField.of_module_finite ℚ K
  exact ⟨of ι, (U_of ι).trans (OpenSubgroup.toSubgroup_injective hu)⟩

/-- Located fields correspond contravariantly to open subgroups. -/
def orderIso : LField ≃o (OpenSubgroup (AbsGal ℚ))ᵒᵈ where
  toEquiv := (Equiv.ofBijective _ ⟨U_injective, U_surjective⟩).trans OrderDual.toDual
  map_rel_iff' := U_le

/-- Field fixed by an open subgroup. -/
def fixed (H : OpenSubgroup (AbsGal ℚ)) : LField := orderIso.symm (OrderDual.toDual H)

@[simp] lemma U_fixed (H) : (fixed H).U = H := orderIso.apply_symm_apply (OrderDual.toDual H)

@[simp] lemma fixed_U (F : LField) : fixed F.U = F := orderIso.symm_apply_apply F

lemma U_sup (F E : LField) : (F ⊔ E).U = F.U ⊓ E.U := orderIso.map_sup _ _

lemma U_inf (F E : LField) : (F ⊓ E).U = F.U ⊔ E.U := orderIso.map_inf _ _

lemma U_bot : (⊥ : LField).U = ⊤ := orderIso.map_bot

lemma index_U (F : LField) : F.U.toSubgroup.index = F.d := by
  change F.base.range.index = _
  rw [F.base.index_range F.base.finite, base_base, RingHom.degree_algebraMap]

@[simp] lemma d_bot : (⊥ : LField).d = 1 := by
  rw [← index_U, U_bot, OpenSubgroup.toSubgroup_top, Subgroup.index_top]

lemma d_dvd {F E : LField} (h : F ≤ E) : F.d ∣ E.d := by
  rw [← index_U, ← index_U]
  exact Subgroup.index_dvd_of_le (U_le.mpr h)

lemma d_mono : Monotone d := fun _ E h => Nat.le_of_dvd E.d_pos (d_dvd h)

lemma d_sup_le (F E : LField) : (F ⊔ E).d ≤ F.d * E.d := by
  rw [← index_U, ← index_U, ← index_U, U_sup]
  exact Subgroup.index_inf_le

lemma normal_U_iff (F : LField) : F.U.toSubgroup.Normal ↔ IsGalois ℚ F := by
  change F.base.range.Normal ↔ _
  rw [F.base.normal_range_iff F.base.finite, base_base, RingHom.isGalois_algebraMap]

end OAI.NumberTheory.Langlands.LField

namespace OAI.NumberTheory.Langlands.GField

instance normal_U (K : GField) : K.U.toSubgroup.Normal :=
  K.normal_U_iff.mpr inferInstance

/-- Galois field fixed by an open normal subgroup. -/
def fixed (H : OpenSubgroup (AbsGal ℚ)) (h : H.toSubgroup.Normal) : GField :=
  ⟨LField.fixed H, by rw [← LField.normal_U_iff, LField.U_fixed]; exact h⟩

@[simp] lemma U_fixed (H) (h) : (fixed H h).U = H := LField.U_fixed _

@[simp] lemma fixed_U (K : GField) (h) : fixed K.U h = K :=
  toLField_injective (LField.fixed_U _)

end OAI.NumberTheory.Langlands.GField
