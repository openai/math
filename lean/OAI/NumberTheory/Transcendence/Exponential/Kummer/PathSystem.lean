module

public import OAI.NumberTheory.Transcendence.Exponential.Kummer.Spec
public import OAI.NumberTheory.Transcendence.Exponential.PathCharacterObstruction

import OAI.NumberTheory.Transcendence.Curves.GM.Galois
import OAI.NumberTheory.Transcendence.Exponential.Kummer.Motion
import OAI.NumberTheory.Transcendence.Groups.RSys.ISum
import OAI.NumberTheory.Transcendence.Shared.PrimeLogs

/-!
# Applying the character obstruction to Kummer systems

Use the path 1 → α on Gm for a given logarithm of α.
Simultaneously for multiplicatively independent α_i, we have motion on
the full Kummer group. Hence the character obstruction.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Kummer

open Matrix Groups Curves Drive PadicLogarithms Arith.Local

variable [CurveTopo] [Perfect] [FreeLine] [ProGalois]
variable {K : IntermediateField ℚ ℂ} [NumberField K] {ι : Type}

theorem exists_sys_single (L : LogData K ι) (i : ι) (h : L.alpha i ≠ 1)
    (S : Set Nat.Primes) :
    ∃ X : RSys qbar (↥S × ↥(GK K)) (Fin 2), PathGenerated X ∧
      X.P = entry tatePeriodUnit (L.ell i) ∧
      ∀ (p : S) (σ : GK K), ∃ g : GL (Fin 2) ℤ_[p.val.val],
        GeneralLinearGroup.map (stdEmbInt _) g = X.T (p, σ) ∧
        GeneralLinearGroup.map PadicInt.toZMod g = entry (modCyc _ σ) (L.kum _ σ i) := by
  obtain ⟨F, -, -, -, hP, hT⟩ := GM.exists_frame L i (fun h' => (h h').elim)
  let V := (F.vertex 1).reindex GM.wordEquiv.symm
  refine ⟨V.sys S, (tensorClosed_pathGenerated _ _).reindex (F.pathGenerated _ _) _, ?_, ?_⟩
  · apply Units.ext
    ext a b
    simp [V, hP, GM.matrix_apply]
  · intro p σ
    refine ⟨GeneralLinearGroup.map (ZHat.proj p.val) (V.gal σ), rfl, ?_⟩
    rw [← MonoidHom.comp_apply, ← GeneralLinearGroup.map_comp,
      ZHat.eq_mod _ (PadicInt.toZMod.comp (ZHat.proj p.val))]
    unfold V
    rw [Vertex.reindex_gal, map_glReindex]
    apply Units.ext
    rw [glReindex_val, hT, entry_val]
    simp

theorem exists_sys [Fintype ι] [DecidableEq ι] (L : LogData K ι)
    (h : LinearIndependent ℚ (fun i : Option ι => i.elim tatePeriod L.ell))
    (S : Set Nat.Primes) :
    ∃ X : RSys qbar (↥S × ↥(GK K)) (Rows ι), PathGenerated X ∧
      X.P = point tatePeriodUnit L.ell ∧ Motion (group ι) S X.T := by
  rw [linearIndependent_tatePeriod_iff] at h
  have ne (i : ι) : L.alpha i ≠ 1 := by
    intro e
    exact one_ne_zero (h (fun _ => 1) {i} (by simp [e]) i (by simp))
  have hi (e : ι → ℤ) (he : ∏ i, L.alpha i ^ e i = 1) : e = 0 := by
    refine funext fun i => h e Finset.univ ?_ i (Finset.mem_univ _)
    simpa using congrArg qbar.val he
  choose X path hP hT using fun i => exists_sys_single L i (ne i) S
  refine ⟨RSys.iSum X, (tensorClosed_pathGenerated _ _).iSum path, ?_, motion L hi _ ?_⟩
  · simp [point, hP]
  · intro p σ
    choose g hg hg' using fun i => hT i p σ
    exact ⟨glBlock g, by simp [map_glBlock, hg], by simp [point, map_glBlock, hg']⟩

public theorem Obstruction.assemblyStep (pco : PathCharacterObstruction) :
    Obstruction := by
  intro ι _ _ _ ℓ ha hi
  let z (i : ι) := Complex.exp (ℓ i)
  let K := IntermediateField.adjoin ℚ (Set.range z)
  have : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨i,rfl⟩; exact ha i)
  have : NumberField K := NumberField.of_module_finite ℚ K
  let L : LogData K ι :=
    { alpha := fun i => ⟨z i, ha i⟩
      mem := fun i => IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩
      ell := ℓ
      exp_ell := fun i => rfl }
  obtain ⟨X, path, hP, motion⟩ := exists_sys L hi Set.univ
  refine pco K _ X path (by simp) _ motion (group_closed _) (group_connected _)
    ((group_definedOver _).mono qbar) _ ?_
  change IsRationalPoint qbar (X.P * (point tatePeriodUnit L.ell)⁻¹)
  rw [hP, mul_inv_cancel]
  exact isRationalPoint_one

end OAI.NumberTheory.Transcendence.Exponential.Kummer
