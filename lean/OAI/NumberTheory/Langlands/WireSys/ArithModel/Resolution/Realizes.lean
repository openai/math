module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.KeepsMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Trimmed
import OAI.NumberTheory.Langlands.AF.SubquotDense.DensityComplete

/-!
# Coherence from realization
-/

public section

namespace OAI.NumberTheory.Langlands.WireSys.ArithModel

open ArithmeticIntersections Arith

variable {C : Ac.{0}} [Tensor C] {S : WireSys C}
    {M : S.ArithModel} {H : M.Resolution}

namespace Resolution

/-- The common part of our resolution specifications. -/
structure Realizes {M : S.ArithModel} (H : M.Resolution) : Prop where
  full : H.Full
  generic : (H.F.toAF.seq H.R.gen).SubquotDense
  realize_cut {X : C} (p : S.pred X) : H.realize.cut (H.cut p) = M.cut p
  cutExact : H.realize.CutExact

theorem Valid.realizes {close} (v : H.Valid close) : H.Realizes :=
  ⟨v.full, v.generates.generic, v.realize_cut, v.cutExact⟩

namespace Realizes

variable (v : H.Realizes)

include v

theorem trimmed : H.R.Trimmed := by
  rw [H.R.trimmed_iff_subquotDense_gen]
  intro Y
  obtain ⟨X,h⟩ := v.generic Y
  exact ⟨H.F X, h⟩

theorem lengthComplete [S.Complete] : LengthComplete H.R.G := by
  refine v.generic.lengthComplete fun X => ?_
  let e : S.pred X ≃ᵢ (H.bundle X).Cut :=
    ⟨Equiv.ofBijective H.cut ⟨H.cut_injective,fun p => v.full p⟩,
      isometry_iff_dist_eq.mpr H.dist_cut⟩
  exact e.completeSpace_iff.mp inferInstance


theorem coherent [M.R.Coherent] [S.Complete] : H.R.Coherent where
  toLengthComplete := v.lengthComplete
  bounded A :=
    let ⟨c,hc⟩ := Coherent.bounded (H.realize.bundle A)
    ⟨c,fun p => (v.cutExact A p ▸ hc _)⟩
  usc A := by
    simp_rw [show A.d = _ from (funext (v.cutExact A)).symm]
    exact (Coherent.usc _).comp H.realize.isometry_g_sub.continuous

theorem d_eq {X : C} (p : S.pred X) : H.d p = M.d p := by
  let A := H.realize.bundle (H.bundle X)
  have hm := A.satMono_of_isIso (M.bundle X) (H.realize.ciso X).hom_isIso
  unfold d
  rw [← v.realize_cut, ← v.cutExact]
  exact (A.d_push _ hm _).symm

theorem dense (h : M.Regular) (X : C) :
    Dense {p | (H.bundle X).Rational p} := by
  have hc : Continuous (H.cut (X := X)) := (isometry_iff_dist_eq.mpr H.dist_cut).continuous
  have hr : DenseRange (H.cut (X := X)) := Function.Surjective.denseRange fun p => v.full p
  refine (hr.dense_image hc (h.dense X)).mono ?_
  rintro _ ⟨p,hp,rfl⟩
  change M.d p ≠ _ at hp
  rw [← v.d_eq] at hp
  exact (H.bundle X).d_ne_bot.mp hp


theorem keepsAt (h : M.Regular) (X : C) :
    H.realize.KeepsAt (H.bundle X) := by
  have := h.coherent
  let A := H.realize.bundle (H.bundle X)
  have key := (h.keepsOpt X).push (A := A)
    (A.satMono_of_isIso _ (H.realize.ciso X).hom_isIso)
  let g := H.realize.giso X
  change g.hom.range ∈ Set.range M.cut → A.KeepsOpt (g.hom.push ⁻¹' _) at key
  have ht : g.hom.range ∈ Set.range M.cut := g.hom_epic.range.symm ▸ (h.keepsOpt X).top
  specialize key ht
  unfold Map.KeepsAt
  convert key using 1
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    obtain ⟨s,rfl⟩ := v.full q
    exact ⟨_, (v.realize_cut _).symm⟩
  · rintro ⟨s,he⟩
    rw [← v.realize_cut] at he
    exact ⟨_, g.hom_monic.push_injective he⟩

end Realizes
end Resolution
end OAI.NumberTheory.Langlands.WireSys.ArithModel
