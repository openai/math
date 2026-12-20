module

public import OAI.NumberTheory.ShaAV.Selmer.Finite
public import OAI.NumberTheory.ShaAV.Selmer.Limit

/-!
# Infinite-level descent

Taking direct limits of the finite descent sequences. We prove existence
and uniqueness of the Kummer map, the projection onto the p-primary part
of Sha, and exactness.
-/

public section

noncomputable section

namespace SAV.AbVar

open scoped TensorProduct
open Selmer

variable {k : Type} [Field k] (A : AbVar k)
  (K : Type) [Field K] [Algebra k K] [NumberField K]
  (p : ℕ)

theorem exists_ofLevel (x : A.SelInf K p) : ∃ i y, A.ofLevel K p i y = x :=
  AddCommGroup.DirectLimit.induction_on x (fun i y => ⟨i, y, rfl⟩)

theorem ofLevel_transition {i j : ℕ} (h : i ≤ j) (x : A.Sel K (p ^ i)) :
    A.ofLevel K p j (A.transition K p i j h x) = A.ofLevel K p i x :=
  AddCommGroup.DirectLimit.of_f (f := A.transition K p) h x

theorem ofLevel_zero (i : ℕ) (x : A.Sel K (p ^ i)) (h : A.ofLevel K p i x = 0) :
    ∃ j hij, A.transition K p i j hij x = 0 :=
  AddCommGroup.DirectLimit.of.zero_exact (f := A.transition K p) i x h

theorem torsion_selInf (x : A.SelInf K p) : ∃ i : ℕ, p ^ i • x = 0 := by
  obtain ⟨i, y, rfl⟩ := A.exists_ofLevel K p x
  exact ⟨i, by rw [← map_nsmul, smul_sel, map_zero]⟩

/-- Projection to Sha. -/
def infToSha : A.SelInf K p →+ A.Sha K :=
  AddCommGroup.DirectLimit.lift _ (A.transition K p) _
    (fun i => A.toSha K (p ^ i)) (fun _ _ h => A.toSha_transition K p h)

theorem infToSha_ofLevel (i : ℕ) (x : A.Sel K (p ^ i)) :
    A.infToSha K p (A.ofLevel K p i x) = A.toSha K (p ^ i) x := by
  exact AddCommGroup.DirectLimit.lift_of (f := A.transition K p) _
    (fun i => A.toSha K (p ^ i)) (fun _ _ h => A.toSha_transition K p h) i x

variable [CharZero k] [PowAPI] [Fact p.Prime]

/-- The projection surjects onto the p-primary part of Sha. -/
theorem mem_range_infToSha (x : A.Sha K) :
    x ∈ (A.infToSha K p).range ↔ ∃ i : ℕ, p ^ i • x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨i, hi⟩ := A.torsion_selInf K p y
    exact ⟨i, by rw [← map_nsmul, hi, map_zero]⟩
  · rintro ⟨i, hi⟩
    obtain ⟨y, rfl⟩ := (A.mem_range_toSha K (level_pos p i) x).mpr hi
    exact ⟨_, A.infToSha_ofLevel K p i y⟩

variable {A K p}

theorem KummerFormula.basic_tmul {κ} (h : A.KummerFormula K p κ) (i : ℕ) (P : A.Point K) :
    κ (basic p i ⊗ₜ[ℤ] P) = A.ofLevel K p i (A.pointSel K (level_pos p i) P) := by
  obtain ⟨x, hx, he⟩ := h i P
  exact he.trans (congrArg _ (Subtype.ext (hx.unique (A.isKummer_pointSel K _ P))))

variable (A K p)

/-- Construction and characterization of the Kummer map in the limit. -/
theorem existsUnique_kummerFormula : ∃! κ, A.KummerFormula K p κ := by
  obtain ⟨κ, hκ, u⟩ := existsUnique_tensor_hom (p := p)
    (fun i => (A.ofLevel K p i).comp (A.pointSel K (level_pos p i)))
    (by intro i P; rw [AddMonoidHom.comp_apply, ← map_nsmul, smul_sel, map_zero])
    (by
      intro i j h P
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ← A.transition_pointSel K p h P,
        ofLevel_transition])
  exact ⟨κ, fun i P => ⟨_, A.isKummer_pointSel K _ P, hκ i P⟩, fun _ h => u _ h.basic_tmul⟩

namespace KummerFormula

variable {A K p} {κ : QpZp p ⊗[ℤ] A.Point K →+ A.SelInf K p}

/-- Injectivity of Kummer: a class mapping to zero dies already at finite level. -/
theorem injective (h : A.KummerFormula K p κ) : Function.Injective κ := by
  rw [injective_iff_map_eq_zero]
  intro t
  obtain ⟨i, P, rfl⟩ := exists_basic_tmul t
  rw [h.basic_tmul]
  intro ht
  obtain ⟨j, hij, hj⟩ := A.ofLevel_zero K p i _ ht
  rw [transition_pointSel, pointSel_eq_zero] at hj
  obtain ⟨Q, hQ⟩ := hj
  rw [← tensor_basic_compat p hij, ← hQ, tensor_basic_zero]

/-- Middle exactness for the infinite descent sequence. -/
theorem range_eq (h : A.KummerFormula K p κ) : κ.range = (A.infToSha K p).ker := by
  apply le_antisymm
  · rintro _ ⟨t, rfl⟩
    obtain ⟨i, P, rfl⟩ := exists_basic_tmul t
    rw [h.basic_tmul, AddMonoidHom.mem_ker, infToSha_ofLevel, toSha_eq_zero _ _ (level_pos p i)]
    exact ⟨P, rfl⟩
  · intro x
    obtain ⟨i, y, rfl⟩ := A.exists_ofLevel K p x
    rw [AddMonoidHom.mem_ker, infToSha_ofLevel, toSha_eq_zero _ _ (level_pos p i)]
    rintro ⟨P, rfl⟩
    exact ⟨_, h.basic_tmul i P⟩

/-- Finiteness of the cokernel of Kummer, given finiteness of Sha. -/
theorem finite_quotient (h : A.KummerFormula K p κ) [Finite (A.Sha K)] :
    Finite (A.SelInf K p ⧸ κ.range) := by
  rw [h.range_eq]
  exact Finite.of_equiv _ (QuotientAddGroup.quotientKerEquivRange (A.infToSha K p)).symm.toEquiv

end KummerFormula

end SAV.AbVar
