module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Descent.Rational
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Wanted.Guarantee
public import OAI.NumberTheory.Langlands.GrunwaldAPI
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocMackey.Mackey

import OAI.NumberTheory.Langlands.GaloisReciprocity.Descent.Decode
import OAI.NumberTheory.Langlands.GaloisReciprocity.Descent.Parity
import OAI.NumberTheory.Langlands.FRep.GeomBasic

/-!
# Descent from every-good matching over ℚ

Here we prove the forward reduction (`prop:g-descent`). The key is to
combine projection with decoding an induction marked by a finite character.
We also use the reduction to get the weak forward theorem. For the standalone
reduction itself, see `Reductions`.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Descent

open ArithmeticGeometry.Langlands
open GlobalLanglandsGroup Selection

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  [PeriodRings] [HasCoeff K] [Corr K] [ParamCorr K] [IsobarSatake]
  [LocCompatible K] [LocSM1 K] [SatakeAPI K]

variable {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ} in
lemma rational_of_wanted (want : Wanted K) : Rational ι := by
  intro X w hs hg hw
  obtain ⟨P, hP, -, h⟩ := want.give (ι := ι) (.id ℚ) hs hg
  have : NeZero X.dim := ⟨hs.dim_pos.ne'⟩
  obtain ⟨π, hm, -⟩ := to_matches rfl hw hP hg.eventually_good h
  exact ⟨_, _, π, hm⟩

variable [LiftAPI K] [AdjAPI K] [LocMackey K] [TensorSS] [ArtGeo] [GeoAPI]
  [MarkerAPI] [GrunwaldAPI] [IndGeomAPI] [IndFrobAPI]
include K

theorem descent_of_inputs : ForwardReduction := by
  intro p _ ι h F _ _ X w n _ hd hs hg hw
  let e := ClosureHom.of (algebraMap ℚ F)
  let r := ClosureHom.id ℚ
  obtain ⟨a, _⟩ := MotionArc.exists_arc K r e e

  -- Project to obtain a candidate, with prescribed Hom dimensions.
  have ht : PairLaw K e ι w := PairLaw.transport (Full.pairLaw (h.full K r 0)) a
  obtain ⟨P, hp, hX⟩ := descends a ht ⟨hs.semisimple, hg, hw⟩ hs
    (fun _ _ _ => Full.exists_test (h.full K r w))

  refine to_matches hd hw hp (eventually_eligible hg) ?_
  intro u hu
  unfold Eligible at hu
  rw [show algebraMap ℚ F = a.f.base from Subsingleton.elim ..] at hu

  -- Match at u by decoding a tag. Use the Hom data plus rational
  -- fullness / every-good hypothesis to recognize that the marked induction
  -- matches at v.
  let v := u.restrict a.f.base
  obtain ⟨Y, hy, ho, good, read⟩ := decode a ι X P {v} (Set.finite_singleton _)
    (by simpa using hu.1) hu.2
  have hz := h.at_good (hX.mark a hy ho) (good v rfl)
  exact read v rfl hz u rfl

theorem weak_of_wanted [GeoWeightPurity] (want : Wanted K) : Weak K where
  all {F} _ _ _ _ _ ι := by
    have hf : ForwardHere F ι := by
      intro X w hs hg hw
      have : NeZero X.dim := ⟨hs.dim_pos.ne'⟩
      obtain ⟨π, -, hm, -⟩ := descent_of_inputs K (rational_of_wanted K want) rfl hs hg hw
      exact ⟨_, _, π, hm⟩
    intro X hg
    exact hf.lift hg

end OAI.NumberTheory.Langlands.GaloisReciprocity.Descent
