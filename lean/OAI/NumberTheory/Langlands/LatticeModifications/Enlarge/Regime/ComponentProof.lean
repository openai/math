module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Regime.Component
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tiling.Saturate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedNeutrals

/-!
# Recovering components

* Apply return to get torsion completeness.
* Return also shift towers as in `Tiling.exists_tiling` (there in the presence
  of diagonal retracts).
* Compare requirements before and after taking the based slice.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Regime

open ArithmeticIntersections Arith Arith.Tiling
open scoped Ac

variable {R : Arith}

private def Towers (R : Arith) : Prop :=
  ∃ V : R.N, len _ V = 1 ∧ ∃ f : Mor V V, Tiles f

private theorem power [LimitsAPI] [DiagonalAPI]
    [Compatible R] [IsDense R] [Trimmed R] : Nonempty (TrimPower R) := by
  let U := UFrame.omega
  obtain ⟨S, L, s, l, _, _, _⟩ := LimitsAPI.trim U (fun _ => R)
  obtain ⟨m, ⟨d⟩⟩ := DiagonalAPI.diag l.pass
  exact ⟨⟨_, U, inferInstance, S, L, inferInstance, inferInstance, s, l, m, d⟩⟩

open Filter Arith.Tiling.Shelf in
private theorem from_return [Compatible R] [IsDense R] [AllLengths R.N]
    (ret : ∃ p : TrimPower R, Reprise p) :
    Full R ∧ Towers R := by
  obtain ⟨⟨I, U, _, S, L, _, _, s, l, m, _⟩, back, cut⟩ := ret
  constructor
  · refine { complete_torsion := ?_ }
    intro X h
    have : IsTorsion (m.c X) :=
      ⟨(m.g.map_isZero h.zero).of_iso (m.fiber.app X)⟩
    apply UniformSpace.complete_of_cauchySeq_tendsto
    intro P hp
    obtain ⟨Q, k⟩ := cauchySeq_tendsto_of_complete
      ((m.isometry_subC X).uniformContinuous.comp_cauchySeq hp)
    obtain ⟨q, t⟩ := cut X P Q
    exact ⟨q, tendsto_iff_dist_tendsto_zero.mpr
      ((tendsto_iff_dist_tendsto_zero.mp k).congr fun i => (t i).symm)⟩
  · -- As in Tiling.exists_tiling
    choose v hv using fun n : ℕ =>
      AllLengths.exists_len (C := R.N) (1 / n.factorial) (by positivity)
    have mass (n) : len _ (stack n.factorial (v n)) = 1 := by
      rw [mass_stack, hv, mul_div_cancel₀ _ (by positivity)]
    obtain ⟨g, hg⟩ := UFrame.CI.exists_tendsto U
    let D : Drum U (fun _ => R.N) := {
      v i := v (g i)
      n i := (g i).factorial
      div k hk := (hg.eventually (eventually_ge_atTop k)).mono
        fun _ => Nat.dvd_factorial hk
      bound := ⟨1, .of_forall fun i => (mass (g i)).le⟩
    }
    have e : len _ (l.pass.neutralAF D.obj) = 1 :=
      tendsto_nhds_unique (l.pass.tendsto_len_neutral _)
        (tendsto_const_nhds.congr fun i => (mass (g i)).symm)
    obtain ⟨V, f, t, x⟩ := back _ _ (D.tiles₂_spin (soft l.pass)).tiles
    exact ⟨V, x.trans e, f, t⟩

section
variable [NeutralTensor R]

private theorem based_towers (t : Towers R) : Towers R.based :=
  let ⟨V, h, _, k⟩ := t
  ⟨R.baseNeutrals V, h, _, k.map R.baseNeutrals.toAF⟩

private theorem based_pencil (p : Pencil R) : Pencil R.based := by
  obtain ⟨L, h, d, ⟨e⟩, a, b, k⟩ := p
  have z : Based L := (Based.add Based.unit Based.unit).of_epi k
  exact ⟨z.lift, (based_bundle _).mpr h, d, ⟨R.basedG.liftIso e⟩, a, b, k⟩

end

public theorem prove_component [LimitsAPI] [DiagonalAPI] : ComponentAPI where
  powers R _ _ _ := by
    have : Compatible R.based := unbase_slice.compatible
    have : IsDense R.based := unbase_slice.isDense
    exact ⟨power, power⟩
  based {R} _ _ _ _ pen ret bat := by
    have len : AllLengths R.based.N :=
      ⟨fun r hr =>
        let ⟨X, k⟩ := AllLengths.exists_len (C := R.N) r hr
        ⟨R.baseNeutrals X, k⟩⟩
    suffices h : Full R.based ∧ Towers R.based from
      ⟨h.1, inferInstance, based_pencil pen, len, h.2, bat⟩
    cases ret with
    | inl ret =>
      obtain ⟨_, t⟩ := from_return ret
      exact ⟨inferInstance, based_towers t⟩
    | inr ret =>
      have : Compatible R.based := unbase_slice.compatible
      have : IsDense R.based := unbase_slice.isDense
      exact from_return ret

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Regime
