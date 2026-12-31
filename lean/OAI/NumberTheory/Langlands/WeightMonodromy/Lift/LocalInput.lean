module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Base
import OAI.NumberTheory.Langlands.Ram.InertiaOrbit
import OAI.NumberTheory.Langlands.MaxUnram
import OAI.NumberTheory.Langlands.PadicIndices

/-!
# The local input for lifts

The common-model and discreteness facts used in arithmetic tubes.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open Polynomial

variable {p : ℕ} [Fact p.Prime]

local notation "ι" => algebraMap (QpBar p) (Cp p)

private lemma mem_base_alg (x : QpBar p) :
    ι x ∈ base p ↔ ‖x‖ ≤ 1 ∧ x ∈ maxUnram ℚ_[p] := by
  rw [mem_base, mem_int, and_iff_left (show ι x ∈ alg p from ⟨x, rfl⟩), norm_algebraMap']
  simp_rw [Cp.smul_algebraMap, (ι).injective.eq_iff]
  exact and_congr_right' ⟨fun h g ↦ h g g.prop, fun h g hg ↦ h ⟨g, hg⟩⟩

private theorem common {L : Type} [NontriviallyNormedField L] [LocalFld L]
    [IsUltrametricDist L] [Algebra ℚ_[p] L] [NormSMulClass ℚ_[p] L]
    (f : L →ₐ[ℚ_[p]] QpBar p) :
    ∃ m : Model p, ∀ x : L, ‖x‖ ≤ 1 → m.Covers (ι (f x)) := by
  classical
  let π : L := uniformizer L
  have hπ := isUnif_uniformizer L
  let S := MulAction.orbit (inertia p) (f π)
  have : Finite S := Ram.finite_inertia_orbit_unif f hπ
  have hc : Nat.card S = ramIndex ℚ_[p] L := Ram.inertia_orbit_card_unif f hπ
  let := Fintype.ofFinite S
  let m : Model p :=
    { pi := ι (f π)
      alg := ⟨_, rfl⟩
      roots := Finset.univ.map ⟨fun x : S => ι x,
        (ι).injective.comp Subtype.val_injective⟩
      mem := by
        intro x
        rw [Finset.mem_map]
        simp_rw [Cp.smul_algebraMap]
        constructor
        · rintro ⟨⟨_, g, rfl⟩, _, rfl⟩
          exact ⟨g, g.prop, rfl⟩
        · rintro ⟨g, hg, rfl⟩
          exact ⟨⟨_, ⟨⟨g, hg⟩, rfl⟩⟩, Finset.mem_univ _, rfl⟩
      norm_eq := by
        rw [Finset.card_map, Finset.card_univ, ← Nat.card_eq_fintype_card, hc,
          norm_algebraMap', Ram.emb_norm, ← norm_uniformizer_padic, norm_uniformizer_eq ℚ_[p] L] }
  refine ⟨m, fun x hx ↦ ?_⟩
  obtain ⟨P, -, hp, hm⟩ := Ram.poly_maxUnram f hπ (x := x) hx
  let c (n) : base p := ⟨ι (f (P.coeff n)), (mem_base_alg _).mpr
    ⟨by rw [Ram.emb_norm]; exact (hm n).1, (hm n).2⟩⟩
  refine ⟨∑ n ∈ Finset.range (P.natDegree + 1), C (c n) * X ^ n, ?_⟩
  rw [← hp, eval_eq_sum_range]
  simp only [map_sum, map_mul, map_pow, ev_C, ev_X]
  rfl

private theorem pair_alg (x y : QpBar p) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ∃ m : Model p, m.Covers (ι x) ∧ m.Covers (ι y) := by
  let L := IntermediateField.adjoin ℚ_[p] {x, y}
  have : FiniteDimensional ℚ_[p] L :=
    IntermediateField.finiteDimensional_adjoin fun _ _ ↦ Algebra.IsIntegral.isIntegral _
  obtain ⟨m, hm⟩ := common (p := p) (L := L) L.val
  exact ⟨m, hm ⟨x, IntermediateField.subset_adjoin _ _ (by simp)⟩ hx,
    hm ⟨y, IntermediateField.subset_adjoin _ _ (by simp)⟩ hy⟩

variable (p)

/-- The two local field inputs used in Lift. -/
public theorem localInput : LocalInput p where
  discrete a ha := by
    obtain ⟨x, hx⟩ := (mem_int.mp (mem_base.mp a.prop).1).2
    have : ι x ∈ base p := hx.symm ▸ a.prop
    rw [← hx, norm_algebraMap'] at ha ⊢
    rw [← norm_uniformizer_padic]
    exact norm_le_maxUnram ((mem_base_alg x).mp this).2 ha
  pair := by
    rintro _ _ ⟨hx, x, rfl⟩ ⟨hy, y, rfl⟩
    apply pair_alg x y
    · rw [← norm_algebraMap' (Cp p) x]
      exact hx
    · rw [← norm_algebraMap' (Cp p) y]
      exact hy

end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
