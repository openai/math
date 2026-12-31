module

public import OAI.NumberTheory.Langlands.PointSpectrum

/-!
# Points on compact orbits

For Lie or full level. We use the uncompleted horizontal category throughout.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}

/-- A compact-place point, defined by compactness of the orbit. -/
@[ext]
structure CompactPt (L : T.Level) where
  pt : L.Pt
  compact : IsCompact (MulAction.orbit L.Z pt)

namespace CompactPt

variable {L : T.Level}

abbrev point (x : L.CompactPt) : Point L.H := x.pt.toPoint

instance act : MulAction L.Z L.CompactPt where
  smul z x := ⟨z • x.pt, by rw [MulAction.orbit_smul]; exact x.compact⟩
  mul_smul z y x := CompactPt.ext (mul_smul z y x.pt)
  one_smul x := CompactPt.ext (one_smul _ x.pt)

@[simp] theorem pt_smul (z : L.Z) (x : L.CompactPt) : (z • x).pt = z • x.pt := rfl

instance : TopologicalSpace L.CompactPt := .induced pt inferInstance

theorem pt_injective : Function.Injective (pt (L := L)) := fun _ _ h => CompactPt.ext h

theorem isEmbedding_pt : IsEmbedding (pt (L := L)) := ⟨⟨rfl⟩, pt_injective⟩

instance : T2Space L.CompactPt := isEmbedding_pt.t2Space

instance : MeasurableSpace L.CompactPt := borel _
instance : BorelSpace L.CompactPt := ⟨rfl⟩

@[fun_prop] theorem continuous_pt : Continuous (pt (L := L)) := isEmbedding_pt.continuous

theorem isEmbedding_point : IsEmbedding (point (L := L)) :=
  WireSys.SubRightAct.Pt.embedding.isEmbedding.comp isEmbedding_pt

theorem point_injective : Function.Injective (point (L := L)) := isEmbedding_point.injective

@[fun_prop] theorem continuous_point : Continuous (point (L := L)) := isEmbedding_point.continuous

instance continuousAct : ContinuousSMul L.Z L.CompactPt := ⟨isEmbedding_pt.continuous_iff.mpr
  (continuous_fst.smul (continuous_pt.comp continuous_snd))⟩

theorem isCompact_orbit (x : L.CompactPt) : IsCompact (MulAction.orbit L.Z x) := by
  rw [isEmbedding_pt.isCompact_iff]
  change IsCompact (pt '' Set.range _)
  rw [← Set.range_comp]
  exact x.compact

-- Also expose the instances under the defeq group at Lie and full levels.
instance : MulAction T.Z (full (T := T)).CompactPt :=
  act (L := (full (T := T)))

instance (q : LieQuotient T.K) : MulAction (TimeGroup q.G) (lie q).CompactPt :=
  act (L := (lie q))

instance : ContinuousSMul T.Z (full (T := T)).CompactPt :=
  continuousAct (L := (full (T := T)))

instance (q : LieQuotient T.K) : ContinuousSMul (TimeGroup q.G) (lie q).CompactPt :=
  continuousAct (L := (lie q))

end CompactPt
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
