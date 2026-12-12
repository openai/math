module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.FamilyCalibration
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory
public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.GenericReduction
public import OAI.NumberTheory.Transcendence.Geo.Deligne.HodgeComparison
import OAI.NumberTheory.Transcendence.IteratedPeriods.CohomologyTruncation
import all OAI.NumberTheory.Transcendence.PeriodRelations.Marked.ProperFlags
import OAI.NumberTheory.Transcendence.PeriodRelations.Proofs.HilbertFunctions
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields

/-!
# Weight and Hodge filtrations of cohomology fibers

Weight is the image of the degree cut on rational cohomology after base
change. The Hodge filtration is determined by the holomorphic truncations.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open AlgebraicGeometry Cell Groups Matrix MumfordTate PeriodRelations.Marked

local notation "idc" => RingHom.id ℂ

private lemma weightFiltration_eq_range_pullB [ArchTheory] [GenericSources]
    {X : Cell (SchFT ℂ)} (h : SmoothProjectiveCell X) (i d w : ℤ) (hd : d = i-w-1) :
    X.W idc ℂ i w = (pullB (Sp.pt idc) ℂ i (X.through d).proj).range := by
  let f := (X.through d).proj
  obtain ⟨_, ⟨a⟩⟩ := Frames.Existence.fin (X.through d).high idc i
  obtain ⟨_, ⟨b⟩⟩ := Frames.Existence.fin X idc i
  have z := GenericSources.cut idc ⟨h.smooth, h.projective⟩ i d w 0 (by omega) b.b a.b
  rw [RSys.tateTwist_zero, b.gsys_W] at z
  have e (v) : b.B (pullMat idc f a.b b.b *ᵥ v) = pullB (Sp.pt idc) ℂ i f (a.B v) := by
    rw [Frames.B_apply, ← (Frames.expresses_pull ..).mulVec, Frames.B_apply, map_sum]
    simp only [map_smul]
  ext x
  obtain ⟨v, rfl⟩ := b.bijective_B.surjective x
  rw [← Frames.mem_W, ← z]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, (e y).symm⟩
  · rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := a.bijective_B.surjective x
    exact ⟨y, b.bijective_B.injective ((e y).trans hx)⟩

theorem CohomologyFiberFiltrations.of_comparison [ArchTheory] [GenericSources] [Geo.HodgeComparison] :
    CohomologyFiberFiltrations where
  hol X s d p h := (h.holomorphic_truncation_at s d p).2
  hol_inj X s d p h := (h.holomorphic_truncation_at s d p).1
  cut X s i w h := by
    unfold CohomologyFiber.W
    rw [weightFiltration_eq_range_pullB (h.baseChange _) i (i-w-1) w rfl, ← ProperFlow.fiber_proj]
    let c := X.through (i-w-1)
    have sq := (Along.comm_bc s.hom c.proj).pullB ℂ i (CohomologyFiber.idpt_pt s)
    ext x
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨z, rfl⟩ := (CohomologyFiber.bch c.high s i ℂ).surjective y
      exact ⟨z, (CohomologyFiber.bch X s i ℂ).injective ((sq z).symm.trans hy)⟩
    · rintro ⟨z, rfl⟩
      exact ⟨_, sq z⟩

/-- Weight and Hodge filtrations at the fibers of smooth projective cells. -/
theorem CohomologyFiberFiltrations.holds : CohomologyFiberFiltrations :=
  @CohomologyFiberFiltrations.of_comparison ArchTheory.assembled GenericSources.holds
    Geo.HodgeComparison.assembled

end OAI.NumberTheory.Transcendence.IteratedPeriods
