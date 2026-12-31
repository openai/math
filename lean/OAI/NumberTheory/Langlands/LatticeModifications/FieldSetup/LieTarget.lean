module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Energy
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The offset ambient space and formula for W. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Langlands

open Matrix Rep Langlands.MGL Filter _root_.Topology
open scoped Matrix.Norms.Operator

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)

private lemma weave_one :
    weave S.n (1 : ArchGL S.n F) = 1 := by
  ext i j v
  change (1 : Matrix _ _ v.Comp) i j = (1 : S.LieBox) i j v
  simp [one_apply, ite_apply]

@[expose] public def rawLie (g : Offset S.n F) : S.LieBox := (weave _ g.val).val

private lemma offsetW_triple (g) :
    S.offsetW g =
      S.triple (coeffArch F).toRingHom (weave S.n g.val) := by
  change S.Winf (ofArch g.val) = _
  rw [recipe_real, arch_ofArch]

public lemma rawLie_one : S.rawLie 1 = 1 :=
  congrArg Units.val S.weave_one

private lemma rawOpen :
    IsOpenEmbedding (fun g : ArchGL S.n F => (weave _ g).val) := by
  let : CompleteSpace S.LieBox := FiniteDimensional.complete ℝ _
  exact Units.isOpenEmbedding_val.comp (weave _).isOpenEmbedding

public lemma rawLie_embed : IsEmbedding S.rawLie :=
  S.rawOpen.isEmbedding.comp IsEmbedding.subtypeVal

public lemma energy_rawLie (g) : S.energy (S.rawLie g) = S.energy 1 :=
  (S.mem_offset _).mp g.property

public lemma energy_range :
    ∀ᶠ x in 𝓝 1, S.energy x = S.energy 1 → x ∈ Set.range S.rawLie := by
  filter_upwards [S.rawOpen.isOpen_range.mem_nhds ⟨1, congrArg Units.val S.weave_one⟩]
  rintro _ ⟨g, rfl⟩ h
  exact ⟨⟨g, (S.mem_offset g).mpr h⟩, rfl⟩

public lemma recipe_offset_embed : IsEmbedding S.offsetW :=
  S.recipe_embed.comp IsEmbedding.subtypeVal

open scoped ContDiff

/-- Smooth near 1; the value on the energy surface is the actual W matrix on Offset. -/
@[expose] public def ambientW (x : S.LieBox) :=
  S.linearTriple (coeffArch F) ((x, Ring.inverse x), 1)

public lemma ambientW_rawLie (g) : S.ambientW (S.rawLie g) = (S.offsetW g).val := by
  rw [ambientW, rawLie, offsetW_triple, linear_triple, Ring.inverse_unit]

public lemma smoothW : ContDiffAt ℝ ω S.ambientW 1 := by
  let : CompleteSpace S.LieBox := FiniteDimensional.complete ℝ _
  have h : ContDiffAt ℝ ω Ring.inverse (1 : S.LieBox) :=
    contDiffAt_ringInverse ℝ (1 : S.LieBoxˣ)
  exact (S.linearTriple (coeffArch F)).toContinuousLinearMap.contDiff.contDiffAt.comp 1
    ((contDiffAt_id.prodMk h).prodMk contDiffAt_const)

public lemma recoverW :
    ∃ L : Matrix S.Main S.Main ℝ →L[ℝ] S.LieBox, Function.LeftInverse L S.ambientW := by
  obtain ⟨T, h⟩ := (S.linearTriple (coeffArch F)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (S.linearTriple_injective _ (coeff_injective ..)))
  exact ⟨((S.pick .std).comp T).toContinuousLinearMap,
    fun x => congrArg (fun z : S.Crate (Arch F) => z.1.1)
      (DFunLike.congr_fun h ((x, Ring.inverse x), 1))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
