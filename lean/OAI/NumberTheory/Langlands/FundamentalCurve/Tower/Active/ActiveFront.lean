module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.ActiveExtension
public import OAI.NumberTheory.Langlands.FundamentalCurve.Persistence

/-!
# Preliminaries for kernels in active extensions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

namespace Active

/-- Compatibility at the active axis. -/
class Front (e : T.Active y) (A : T.Atlas) [A.Valid] : Prop where
  valid : (e.atlas A).Valid
  good : (e.atlas A).label.source.Good e.tower.sample 1
  kernel {w : ℝ} (hw : 0 ≤ w) (f : Profile T.K) :
    e.cut (A.kernel y hw f) = (e.atlas A).label.kernel w f

/-- Compatibility at the active axis. -/
class Here (e : T.Active y) : Prop where
  core {X : B.R.N} (p : (T.prod J).pred X) :
    e.tower.sample.Core (e.F.bundle X) (e.cut p)
  act {X : B.R.N} (z : T.Z) (p : (T.prod J).pred X) :
    e.cut (T.actAt y z p) = e.tower.sample.act (e.F.bundle X) z (e.cut p)

variable (e : T.Active y) (A : T.Atlas) [A.Valid]

theorem front_valid [e.Front A] : (e.atlas A).Valid := Front.valid

theorem front_good [e.Front A] : (e.atlas A).label.source.Good e.tower.sample 1 :=
  Front.good

instance [e.Here] : e.self.Invariant where
  core := Here.core
  act p z := ⟨_,Here.act z p⟩

variable [B.Valid] [T.Valid] [SecondCountableTopology T.K]
  [LevelSourceAPI] [TowerPersistenceAPI] [e.Valid]

theorem here : e.Here := by
  have : e.tower.Valid := T.map_valid e.strong e.preserves
  let L := Level.full (T := e.tower)
  exact ⟨fun p => (L.mem_iff_core _).mp (e.horizontal p), fun z p =>
    (e.equivariant z p).trans (L.eval_eq_act z _)⟩

theorem front [AtlasMapAPI] : e.Front A := by
  have : e.tower.Valid := T.map_valid e.strong e.preserves
  have va := e.atlas_valid A
  refine ⟨va,(e.atlas A).isTape.source_good,?_⟩
  intro w hw f
  erw [Atlas.kernel, T.enter_of_mem y (A.isTape.mem_kernel hw f), axis]
  exact (AtlasMapAPI.atlas_kernel A e.strong e.preserves w f).symm

end Active
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
