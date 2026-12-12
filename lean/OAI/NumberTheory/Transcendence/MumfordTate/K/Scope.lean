module

public import OAI.NumberTheory.Transcendence.MumfordTate.K.ScopeDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ModelTheorem
public import OAI.NumberTheory.Transcendence.MumfordTate.G.Lift
import OAI.NumberTheory.Transcendence.Groups.RSys.GenericFull

/-! # Assembly: scope -/

namespace OAI.NumberTheory.Transcendence.MumfordTate.K

open Groups Deep
open IntermediateField

public theorem LiftScope.assemblyStep
    [AbsoluteComparison] [G.ModelReady] [G.ReadyComparison] : LiftScope := by
  have := G.ModelReady.ready comparisonPP
  have := G.ReadyComparison.comparing comparisonPP
  constructor
  · intro n _ _ X
    refine ⟨fun hx => HGeometric.lift comparisonPP hx, ?_⟩
    rintro ⟨F, _, Y, hy, rfl⟩
    exact GeometricAt.arch hy (nf_le_qbar F)
  · intro F _ n m _ _ _ _ X hx Y hy f
    constructor
    · intro hf
      let d := X.dR Y f
      have hd : IsRationalPoint qbar d := hf.rat_dR
      simp only [isRationalPoint_matrix_iff, isRationalPoint_iff_mem] at hd
      let E := adjoin ℚ (Set.range fun t : m × n => d t.1 t.2)
      have : FiniteDimensional ℚ E := by
        apply finiteDimensional_adjoin
        rintro _ ⟨⟨i, j⟩, rfl⟩
        exact (mem_algebraicClosure_iff.mp (hd i j)).isIntegral
      let L := F ⊔ E
      have h : F ≤ L := le_sup_left
      have h' : E ≤ L := le_sup_right
      have : NumberField L := NumberField.of_module_finite ℚ _
      refine ⟨L, this, h, ?_⟩
      apply (comparisonPP.comparison _ (.sum (GeometricAt.base hx h)
        (GeometricAt.base hy h))).generic.isHom_iff f |>.mpr
      exact ⟨hf.rat, isRationalPoint_matrix_iff.mpr fun i j =>
        isRationalPoint_iff_mem.mpr (h' (subset_adjoin _ _ ⟨(i,j),rfl⟩))⟩
    · rintro ⟨L, _, h, hf⟩
      exact hf.restrict (nf_le_qbar L) RI.hod
  · intro F _ n _ _ X Y hx hy e
    have h := congrArg RSys.P e
    exact Geometric.ext hx hy h

end OAI.NumberTheory.Transcendence.MumfordTate.K
