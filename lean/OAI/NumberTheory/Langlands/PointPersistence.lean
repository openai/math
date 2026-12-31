module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PersistenceCuts
public import OAI.NumberTheory.Langlands.TowerSpectrum

/-! # Restriction of spectra along ambient extension -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open ArithmeticIntersections Arith FundamentalCurve Topology
open scoped Ac

namespace WireSys.SubRightAct

variable {R S : Arith} [R.NeutralTensor] [S.NeutralTensor]
  {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  (D : R.wires.SubRightAct G) (E : S.wires.SubRightAct H)

local instance : Nonempty (Point R) := ⟨Point.generic R⟩

@[no_expose] def liftAmbient : D.Spec → Point R := Function.invFun D.restrictSpec

def pullSpec (m : Map R S) (x : E.Spec) : D.Spec :=
  D.restrictSpec ((E.liftAmbient x).restrict m)

variable {m : Map R S}

structure SpecPull (h : m.Strong) (f : G →* H) : Prop where
  carries : h.wireEmb.Carries D (E.comp f)
  ambient (y : Point S) : D.pullSpec E m (E.restrictSpec y) = D.restrictSpec (y.restrict m)
  generic : D.pullSpec E m (Point.generic _) = Point.generic _
  continuous : Continuous (D.pullSpec E m)
  surjective : Function.Surjective (D.pullSpec E m)
  equivariant (z : G) (y : E.Spec) :
    D.pullSpec E m (E.actPoint (f z) y) = D.actPoint z (D.pullSpec E m y)
  gap (y : E.Spec) {X} {p q : R.wires.pred X} :
    D.sub.mem p → D.sub.mem q →
    E.wspGap y (h.wireEmb p) (h.wireEmb q) = D.wspGap (D.pullSpec E m y) p q
  wsp_of (x : D.Pt) (y : E.Pt) (he : D.pullSpec E m y = x)
      {X} {p : R.wires.pred X} : D.sub.mem p →
    E.wsp y (h.wireEmb p) = h.wireEmb (D.wsp x p)

structure Persistent (h : m.Strong) (f : G →* H) : Prop extends D.SpecPull E h f where
  unique (y z : E.Spec) :
    ¬(D.pullSpec E m y).IsGeneric → D.pullSpec E m y = D.pullSpec E m z → y = z

variable {D E}

theorem Separated.restrict_lift (hD : D.Separated) (x : D.Spec) :
    D.restrictSpec (D.liftAmbient x) = x :=
  Function.rightInverse_invFun (hD.lift _) x

namespace Persistent

variable {h : m.Strong} {f : G →* H} (he : D.Persistent E h f)

include he in
theorem exists_lift (x : D.Pt) : ∃ y : E.Pt, D.pullSpec E m y = x := by
  obtain ⟨y,hy⟩ := he.surjective x.toPoint
  refine ⟨⟨y,fun g => x.ng ?_⟩,hy⟩
  rw [← hy, Point.isGeneric_iff.mp g, he.generic]
  exact Point.isGeneric_generic

@[no_expose] def liftPt (he : D.Persistent E h f) (x : D.Pt) : E.Pt :=
  (he.exists_lift x).choose

theorem pull_lift (x : D.Pt) : D.pullSpec E m (he.liftPt x) = x :=
  (he.exists_lift x).choose_spec

theorem lift_eq (x : D.Pt) (y : E.Spec) : (he.liftPt x).toPoint = y ↔
    x.toPoint = D.pullSpec E m y := by
  refine ⟨fun h => ?_,fun h => he.unique _ _ ?_ ((he.pull_lift x).trans h)⟩
  · rw [← h, he.pull_lift]
  · rw [he.pull_lift]; exact x.ng

theorem liftPt_eq (x : D.Pt) (y : E.Pt) : he.liftPt x = y ↔ x.toPoint = D.pullSpec E m y :=
  Pt.injective.eq_iff.symm.trans (he.lift_eq x y)

theorem injective : Function.Injective he.liftPt := by
  intro x y h
  apply Pt.injective
  rwa [he.liftPt_eq, he.pull_lift] at h

theorem lift_smul (z : G) (x : D.Pt) :
    he.liftPt (z • x) = f z • he.liftPt x := by
  rw [he.liftPt_eq, Pt.toPoint_smul, Pt.toPoint_smul, he.equivariant, he.pull_lift]

theorem wsp (x : D.Pt) {X} {p : R.wires.pred X} (hp : D.sub.mem p) :
    E.wsp (he.liftPt x) (h.wireEmb p) = h.wireEmb (D.wsp x p) :=
  he.wsp_of _ _ (he.pull_lift x) hp

theorem embedding [HavePointCore] : IsOpenEmbedding he.liftPt := by
  refine .of_continuous_injective_isOpenMap ?_ he.injective (fun U hU => ?_)
  · apply Pt.embedding.isInducing.continuous_iff.mpr
    refine continuous_iff_isClosed.mpr fun K hK => ?_
    convert (he.continuous.isClosedMap K hK).preimage Pt.continuous_toPoint using 1
    ext x
    constructor
    · exact fun hx => ⟨_,hx,he.pull_lift x⟩
    · rintro ⟨y,hy,h⟩
      change (he.liftPt x).toPoint ∈ K
      exact (he.lift_eq x y).mpr h.symm ▸ hy
  · convert ((Pt.embedding.isOpenMap _ hU).preimage he.continuous).preimage
      Pt.continuous_toPoint using 1
    ext y
    exact exists_congr fun x => and_congr_right' (he.liftPt_eq x y)

end Persistent
end WireSys.SubRightAct

namespace FundamentalCurve

class SpectrumPersistenceAPI : Prop extends HaveSpectrum, PersistenceAPI where
  lie {B B' : Base} [B.Valid] [B'.Valid] [B.R.NeutralTensor] [B'.R.NeutralTensor]
      {m : Map B.R B'.R} (h : m.Strong) (hp : B.Preserves B' m)
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [IsCompactLie G] {d : PrimeMotion B.P G} (hd : d.IsLevel) :
    d.D.Persistent (d.extend m B'.P).D h (.id _)
  tower {B B' : Base} [B.Valid] [B'.Valid] [B.R.NeutralTensor] [B'.R.NeutralTensor]
      {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
      {m : Map B.R B'.R} (h : m.Strong) (hp : B.Preserves B' m) (L : T.Level) :
    L.D.Persistent (L.map B' m).D h
      (TimeGroup.map (L.isoMap B' m : L.K →ₜ* _)).toMonoidHom

variable [SpectrumPersistenceAPI]
variable {B B' : Base} [B.Valid] [B'.Valid] [B.R.NeutralTensor] [B'.R.NeutralTensor]

theorem _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.IsLevel.persistent
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [IsCompactLie G] {d : PrimeMotion B.P G}
    (hd : d.IsLevel) {m : Map B.R B'.R} (h : m.Strong) (hp : B.Preserves B' m) :
    d.D.Persistent (d.extend m B'.P).D h (.id _) :=
  SpectrumPersistenceAPI.lie h hp hd

theorem Tower.Level.persistent {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    (L : T.Level) {m : Map B.R B'.R} (h : m.Strong) (hp : B.Preserves B' m) :
    L.D.Persistent (L.map B' m).D h
      (TimeGroup.map (L.isoMap B' m : L.K →ₜ* _)).toMonoidHom :=
  SpectrumPersistenceAPI.tower h hp L

end FundamentalCurve
end OAI.NumberTheory.Langlands
