module

public import OAI.NumberTheory.Langlands.PNT.PNTDensity
public import OAI.NumberTheory.Langlands.AdeleLevel

import OAI.NumberTheory.Langlands.NormOneIdeleClassCompactness
import OAI.NumberTheory.Langlands.GaloisReciprocity.Parting.PowerTests
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Choosing a level of ideles governed by power tests
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Parting

open Set _root_.Filter Topology

variable {F : Type} [Field F] [NumberField F]

private theorem dense [PNT.FrobeniusDensity] {S : Set (Place F)} (h : S.Finite) :
    Dense {σ : AbsGal F | ∃ v : FinPlace F, v.toPlace ∉ S ∧
      ∃ τ : AbsGal v.Comp, IsConj (v.loc.galMap τ) σ} := by
  have hs : {v : FinPlace F | v.toPlace ∉ S} ∈ degreeOne F := by
    apply degreeOne_le_cofinite
    change (Place.finite ⁻¹' S)ᶜ ∈ _
    rw [mem_cofinite, compl_compl]
    exact h.preimage (fun _ _ _ _ ↦ Place.finite.inj)
  apply (PNT.FrobeniusDensity.dense_arithmetic hs).mono
  rintro _ ⟨v, hv, g, rfl⟩
  exact ⟨v, hv, _, isConj_iff.mpr ⟨g, rfl⟩⟩

private theorem openPow (k : Type) [NontriviallyNormedField k] [CompleteSpace k] [CharZero k]
    {n : ℕ} (hn : 0 < n) :
    IsOpen ((powMonoidHom (α := kˣ) n).range : Set kˣ) := by
  apply Subgroup.isOpen_of_mem_nhds (g := 1)
  have h : range (· ^ n : k → k) ∈ 𝓝 (1 : k) := by
    rw [← one_pow (M := k) n, ← (hasStrictDerivAt_pow n _).map_nhds_eq]
    · exact range_mem_map
    · simp [hn.ne']
  filter_upwards [Units.continuous_val.continuousAt (x := (1 : kˣ)) h]
  rintro x ⟨y, hy⟩
  have : y ≠ 0 := by
    rintro rfl
    exact x.ne_zero (hy.symm.trans (zero_pow hn.ne'))
  exact ⟨Units.mk0 y this, Units.ext hy⟩

/-- Input from S-unit theorem. -/
@[expose] public def UnitsFG : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (S : Set (Place K)), S.Finite →
    (∀ v, Place.infinite v ∈ S) → Group.FG (sUnits S)

/-- Open subgroup of ideles tailored for prescribing local characters.
Its principal ideles already come from m-th powers; its image modulo principals
contains (2m)-th powers, witnessed by (2m)-th powers in the subgroup. -/
public theorem refined [PNT.FrobeniusDensity] (fg : UnitsFG)
    {S : Set (Place F)} (hS : S.Finite) {m : ℕ} (hm : 0 < m) :
    ∃ H : Subgroup (Idele F), IsOpen (H : Set (Idele F)) ∧
      (∀ v ∈ S, ∀ x, Idele.single v x ∈ H) ∧
      (∀ a, Idele.principal F a ∈ H → ∃ b, b ^ m = a) ∧
      (∀ c, ∃ x : Idele F, IdeleClass.mk F x = c ∧ x ^ (2 * m) ∈ H) := by
  -- Enlarge level to absorb ideal class obstruction.
  obtain ⟨s, hs⟩ := IdeleClass.exists_level_eq_top F
  let L := S ∪ (s : Set _) ∪ range Place.infinite
  have fin : L.Finite := (hS.union s.finite_toSet).union (finite_range _)
  have sub : S ⊆ L := fun _ h ↦ .inl (.inl h)
  have top : IdeleClass.level L = ⊤ := by
    apply top_unique
    rw [← hs]
    exact IdeleClass.level_mono (fun _ h ↦ .inl (.inr h))
  have := fg _ fin (fun _ ↦ .inr (mem_range_self _))

  obtain ⟨T, hT, away, test⟩ := power_tests L (dense fin) hm (sUnits L)
  let late (v : FinPlace F) := (powMonoidHom (α := v.Compˣ) (2 * m)).range
  refine ⟨Idele.level L ⊓ ⨅ v ∈ T, (late v).comap (Idele.eval v.toPlace), ?_⟩
  simp only [Subgroup.mem_inf, Subgroup.mem_iInf, Subgroup.mem_comap,
    map_pow, Subgroup.coe_inf, Subgroup.coe_iInf]
  refine ⟨(Idele.isOpen_level L).inter ?_, ?_, ?_, ?_⟩
  · exact hT.isOpen_biInter fun v _ ↦ (openPow _ (by positivity)).preimage
      (Idele.eval v.toPlace).continuous
  · intro v hv x
    refine ⟨(Idele.single_mem_level x).mpr (by simp [sub hv]), ?_⟩
    intro w hw
    change Idele.single v x w.toPlace ∈ _
    have ne : w.toPlace ≠ v := fun h ↦ away w hw (h ▸ sub hv)
    rw [Idele.single_of_ne ne]
    exact one_mem _
  · rintro a ⟨ha, ht⟩
    apply test a ha
    intro v hv
    obtain ⟨x, hx⟩ := ht v hv
    exact ⟨x, congrArg Units.val hx⟩
  · intro c
    have : c ∈ IdeleClass.level L := by simp [top]
    obtain ⟨x, hx, rfl⟩ := IdeleClass.mem_level.mp this
    refine ⟨x, rfl, pow_mem hx _, ?_⟩
    exact fun _ _ ↦ ⟨_, rfl⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Parting
