module

public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.SpecPull.SpecSquare
public import OAI.NumberTheory.Langlands.FundamentalCurve.Persist.LieVoyage
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointStatement

/-! Spectrum persistence, including identification with categorical pull. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Topology Filter WireSys SubRightAct

def Voyaging {R S : Arith} [R.NeutralTensor] [S.NeutralTensor]
    {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    (D : R.wires.SubRightAct G) (E : S.wires.SubRightAct H) {m : Map R S} (h : m.Strong) :=
  (∃ i : Ship D E h, Sound h i) ∧
  ∀ i : Ship D E h, Sound h i → D.pullSpec E m = Point.restrict i.toMap

class SpectrumPersistence : Prop extends SpectrumPersistenceAPI where
  voyageLie {B C : Base} [B.Valid] [C.Valid] [B.R.NeutralTensor] [C.R.NeutralTensor]
      {m : Map B.R C.R} (h : m.Strong) (p : B.Preserves C m)
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [IsCompactLie G] {d : PrimeMotion B.P G} (level : d.IsLevel) :
    Voyaging d.D (d.extend m C.P).D h
  voyageTower {B C : Base} [B.Valid] [C.Valid] [B.R.NeutralTensor] [C.R.NeutralTensor]
      {m : Map B.R C.R} (h : m.Strong) (p : B.Preserves C m)
      {T : Tower B} [T.Valid] [SecondCountableTopology T.K] (L : T.Level) :
    Voyaging L.D (L.map C m).D h

namespace Persist

open Tower

variable [PointTheorems] [PersistenceAPI]
    {B C : Base} [B.Valid] [C.Valid] [B.R.NeutralTensor] [C.R.NeutralTensor]
    {m : Map B.R C.R}
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    (h : m.Strong) (p : B.Preserves C m)

include p

theorem towerVoyage (L : T.Level) : Voyage L.D (L.map C m).D h :=
  letI := T.map_valid h p
  ⟨L.structured, (L.map C m).structured,
    ⟨(PointTheorems.towerPlus L _).toSpin⟩,
    ⟨(PointTheorems.towerPlus (L.map C m) _).toSpin⟩,
    (L.carries h p).maps⟩

variable [LieRange] [TapeMap.PhaseAPI] [BasedLiftAPI false] [HaveCanSpec]

theorem tower (L : T.Level) :
    L.D.Persistent (L.map C m).D h
      (TimeGroup.map (L.isoMap C m : L.K →ₜ* _)).toMonoidHom := by
  let := T.map_valid h p
  have j := towerVoyage h p L
  have s := j.spec (L.carries h p)
  refine ⟨s, ?_⟩
  cases L with
  | lie q => exact (lie h p (Valid.level q)).unique
  | full =>
    intro x y nx e
    apply (T.map C m).specLimit.embedding.injective
    funext q
    let L : T.Level := .lie q
    have ss := Level.quotientPoints L.le_full
    have k := Level.quotientPoints (L.map C m).le_full
    have stage := lie h p (Valid.level (T := T) q)
    exact s.project_eq j.right.toSeparated k.le stage ss nx e

omit p in
theorem assembly : SpectrumPersistence where
  lie h p _ _ _ _ _ _ _ l := lie h p l
  tower h p L := tower h p L
  voyageLie h p _ _ _ _ _ _ _ l :=
    let j := lieVoyage h p l
    ⟨exists_sound h j.b j.c j.moves,fun _ ↦ j.pull⟩
  voyageTower h p _ _ _ L :=
    let j := towerVoyage h p L
    ⟨exists_sound h j.b j.c j.moves,fun _ ↦ j.pull⟩

end Persist

end OAI.NumberTheory.Langlands.FundamentalCurve
