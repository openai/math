module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.Access
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.Positive
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.Nori
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTate
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ArchTheorem
public import OAI.NumberTheory.Transcendence.Geo.Kahler.HodgePolar
import OAI.NumberTheory.Transcendence.Groups.RSys.Torsor
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion

/-! Assembling inputs for André motives from gauge and the
period theorem for Hodge systems. -/

public section
noncomputable section

open AlgebraicGeometry Matrix

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre

open Groups Cell Betti MumfordTate

variable {X : SP} {i : ℤ} {n : Type}

section

variable [HBFinite]

private lemma frame_extend
    (r : (Cell.single X.alg).Frames (algebraMap qbar ℂ) i n) :
    ∃ s : Frame X i n, s.pair = r :=
  ⟨⟨r, ordinaryBasis _ _ _ r.b, ordinaryBasis_apply _⟩, rfl⟩

theorem FrameFacts.assemblyStep [Frames.Existence] [Frames.PeriodBC] :
    FrameFacts where
  exists_frame X i := by
    obtain ⟨d, ⟨r⟩⟩ := (Cell.single X.alg).exists_frames (algebraMap qbar ℂ) i
    obtain ⟨s,_⟩ := frame_extend r
    exact ⟨d, ⟨s⟩⟩
  extend := frame_extend
  reads r v := by
    rw [show r.plain.P = r.pair.period from rfl, r.pair.D_period]
    simp only [Frames.B_apply, map_sum, map_smul, Frames.bc, singleB_castB, r.bc]

private lemma c_eq (r : Frame X i n) :
    r.c = ordinaryBasis _ _ _ r.pair.b := by
  ext a
  exact (r.bc a).trans (ordinaryBasis_apply r.pair.b a).symm

end

theorem Access.assemblyStep [ArchTateTheory] (P : ProjectiveRanks) :
    Access where
  via := by
    refine ⟨Sum.elim id (fun σ => fromGauge P (jumpGauge qbarMap σ.1)), ⟨?_⟩, ?_⟩
    · rintro (g|σ)
      · rfl
      · change gl1.symm (gl1 _) = _
        rw [gl1.symm_apply_apply]
        exact (reads_hTate .val).read (.inr σ)
    · intro X i n _ _ f
      constructor
      rintro (g|σ)
      · rfl
      · change (fromGauge P _).gl X f.c = _
        erw [c_eq, fromGauge_gl]
        exact (f.pair.reads_hsys .val).read (.inr σ)

private lemma less [DecidableEq n] [Fintype n] (A : ASys n) (Y : HSys n)
    (e : A.P = Y.P) (h : ∀ g, A.T g ∈ Y.group)
    (hy : Y.Generic) :
    A.Generic := by
  have le : A.group ≤ Y.group :=
    A.group_le Y.zClosed_group Y.definedOver_group h (by
      intro σ hσ
      change A.P⁻¹ * twist σ A.P ∈ Y.group
      rw [e]
      exact Y.jump_mem_group hσ)
  refine Set.Subset.antisymm
    (zClosureOver_minimal (Set.singleton_subset_iff.mpr A.P_mem_torsor)
      A.zClosed_torsor A.definedOver_torsor) ?_
  rw [e, hy]
  intro q hq
  apply Y.mem_torsor.mpr
  rw [← e]
  exact le (A.mem_torsor.mp hq)

theorem SingleGeneric.assemblyStep [ArchTateTheory] [HComparisonTheorem]
    (mt : OpMT) : SingleGeneric := by
  intro A av n _ _ f
  have hg : HGeometric (f.pair.hsys.dual.sum hTate) :=
    .sum (.dual (f.pair.hsys_geometric .val)) geometric_hTate
  refine less _ _ rfl ?_ (HGeometric.hComparison hg).generic
  intro g
  apply RSys.mt_le_group _ id
  rw [RSys.sum_T, RSys.dual_T]
  change glSum (glDual (g.gl _ f.c), gl1.symm g.chi) ∈ _
  have he : gl1.symm g.chi = g.chi • 1 := by
    apply gl1.injective
    rw [gl1.apply_symm_apply, gl1_smul, map_one, mul_one]
  rw [c_eq, he]
  exact mt g av f.pair

theorem Positive.assemblyStep [ArchTateTheory] [HodgePolar] (P : ProjectiveRanks) :
    Positive := by
  refine ⟨fromGauge P (hodgeGauge qbarMap weilParam), ?_, ?_⟩
  · apply Units.ext
    change (gl1 ((GSys.tate qbarMap).T _)).val = 1
    rw [GSys.tate_gl1, chi_hodgeGauge]
    simp [weilParam]
  · intro X ι _ e he
    obtain ⟨x,h⟩ := (HodgePolar.polarizes qbarMap).projective ι
    exact ⟨x, h X.alg e X.dim X.smooth
      (fun y => X.alg.π.isLocallyConstant_rdim.apply_eq_of_preconnectedSpace y _) he⟩

end OAI.NumberTheory.Transcendence.MixedTate.Andre
