module

public import OAI.NumberTheory.Langlands.LevelPlace
public import OAI.NumberTheory.Langlands.FundamentalCurve.ScalarArtin

/-! # Artin-level arch points form a finite discrete orbit -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

variable {B : Base} (T : Tower B)

theorem toArtin_injective (F : GField) :
    Function.Injective ((artin T F).toArtin le_rfl) := by
  intro x y
  obtain ⟨k, rfl⟩ := (artin T F).proj_surjective x
  obtain ⟨l, rfl⟩ := (artin T F).proj_surjective y
  rw [toArtin_proj, toArtin_proj, proj_eq]
  change _ → _ ∈ (LieQuotient.artin T.K F).kernel
  rw [LieQuotient.kernel_artin, MonoidHom.mem_ker]
  intro h
  change GalCompact.artin T.K F _ = 1
  rw [map_div, h, div_self']

instance (F : GField) : Finite (artin T F).K :=
  Finite.of_injective _ (toArtin_injective T F)

instance : Subsingleton (artin T ScalarArtin.F).K :=
  ⟨fun _ _ => toArtin_injective T ScalarArtin.F (Subsingleton.elim _ _)⟩

variable {T} [B.R.NeutralTensor] {L : T.Level} [L.CompactLaws]

theorem CompactPt.reached {x y : L.CompactPt} (hx : x.label = none) (hy : y.label = none) :
    ∃ k : L.K, ((1,k) : L.Z) • x = y := by
  obtain ⟨z, hz⟩ := (x.label_eq y).mp (hx.trans hy.symm)
  obtain ⟨w, hw, ew⟩ := (x.times z.1.toAdd).mp (by rw [hx]; simp)
  have ew' : w.1 = z.1 := Multiplicative.toAdd.injective ew
  refine ⟨(z*w⁻¹).2, ?_⟩
  rw [show ((1, (z*w⁻¹).2) : L.Z) = z*w⁻¹ from Prod.ext (by simp [ew']) rfl]
  rw [mul_smul, inv_smul_eq_iff.mpr hw.symm, hz]

theorem CompactPt.isOpen_none [Finite L.K] (x : L.CompactPt) (hx : x.label = none) :
    IsOpen ({x} : Set L.CompactPt) := by
  let S := {y : L.CompactPt | y.label = none}
  have s : S.Finite := (Set.finite_range (fun k => ((1,k) : L.Z) • x)).subset
    fun _ hy => reached hx hy
  have : S \ (S \ {x}) = {x} := by
    ext y; by_cases h : y = x <;> simp [h, S, hx]
  rw [← this]
  exact (isOpen_label _).sdiff s.sdiff.isClosed

theorem CompactPt.eq_none [Subsingleton L.K] {x y : L.CompactPt}
    (hx : x.label = none) (hy : y.label = none) : x = y := by
  obtain ⟨k, h⟩ := reached hx hy
  rwa [show ((1,k) : L.Z) = 1 by ext; exact rfl; exact Subsingleton.elim _ _, one_smul] at h

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
