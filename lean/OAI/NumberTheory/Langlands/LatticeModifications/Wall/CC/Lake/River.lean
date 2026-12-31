module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Lake.Thaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Lake.Spool
public import OAI.NumberTheory.Langlands.Runway
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.PeakBody.PeakSkiff
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BrookeAPI

/-!
# Orientation formula in generic coordinates
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}


open _root_.CategoryTheory AG Space Ordnance

variable {D : Ordnance S} {f : Fan S} (X : D.PeakBody f) {A B : R.Alg}

namespace Lake

abbrev Sheet := R.line ×ₛ S.atlas X.O.level
abbrev Dry := (Sheet X).onSet (ptMap prod.fst ⁻¹' R.generic)
abbrev grassy := st (Dry X).ι (R.meadow S.Rung)

lemma dry_unit : CurrentUnit ((Dry X).ι ≫ prod.fst) :=
  fun {_} z => (generic_unit _).mp z.property

lemma dry_open : OpenImm (Dry X).ι :=
  openImm_onSet (generic_open.preimage (continuous_ptMap _))

abbrev toLand := coil f (spool f (dry_unit X)) ≫ grassy X ≫ nd _ f.meadow

variable {X} (b : Bridge X)
    {U : Space R.k} {u : U ⟶ b.deck.space} (g : Set.range (ptMap u) ⊆ b.deck.generic)

def rises (g : Set.range (ptMap u) ⊆ b.deck.generic) :
    U ⟶ (Dry X).space ×ₛ R.meadow S.Rung :=
  let j := u ≫ b.deck.vRaw
  prod.lift ((Dry X).lift (j ≫ prod.fst) (fun z p => g ⟨point z p,rfl⟩))
    (j ≫ prod.snd)

lemma rises_land : rises b g ≫ toLand X = (u ≫ proj X) ≫
    prod.lift (X.port ≫ X.O.forget) X.P.dir := by
  ext A z : 2
  exact Prod.ext rfl ((b.calm.mem _ ((blue_point (y := u.app z)).mp
    fun p => g ⟨point z p,rfl⟩) _).mp (u.app z).property).symm

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k]
  [ChartDimAPI R.k] [Slick R.k] [ChartChowAPI R.k] [FlatBasic R.k] [Good (pt R.k)]
  [MeadowQP R.toGround] [R.Basis] [PeakGeoAPI S] [BrookeAPI R]

lemma flow (X : D.PeakBody f) [NeZero X.O.level] (k : X.skiff.Valid)
    (b : Bridge X) (w : Floe X) (z : tide X)
    (m : Match w X.skiff.current z) : b.deck.Flow z := by
  intro U u p g
  obtain ⟨q,mq⟩ := m.day p (g.trans (by intro y; cases y; exact id))
  have hi : Set.range (ptMap ((u ≫ proj X) ≫ X.skiff.base)) ⊆ X.O.generic := by
    rintro _ ⟨y,rfl⟩
    have h := g ⟨y,rfl⟩; cases y; exact h
  refine mq.trans ((k.facts.eval q hi).trans (congrArg (fun c => Op.eval c (ptClass _)) ?_))
  have ts : PerfectQP (Sheet X) := R.timeline_pqp.prod flightPQP
  have td := ts.openImm (dry_open X)
  have tv : PerfectQP (R.meadow S.Rung) := MeadowQP.pqp _
  have hu : BFlat (rises b g) 0 := by
    have op : OpenImm (grassy X) := (dry_open X).base (st_cart ..)
    refine (Slick.et_bsmooth p.domain (td.prod tv)
      (ChartedAPI.etale_of_comp ?_ op.etale)).flat
    exact b.valid.etale_raw p.etale g
  have rep : ∀ {T : Space R.k}, PerfectQP T → BRep (toPt T) :=
    fun h => letI := h.good; BMLaws.rep_good _
  let x := X.O.totalWaterOp
  let y := x.chain (flatOp (Dry X).ι)
  have lr : Canal y x (Dry X).ι := ⟨rep ts,(dry_open X).bsmooth.flat,rfl⟩
  have rr : Canal (R.meadowOp _) f.payload.op f.meadow :=
    ⟨rep k.payload.pqp,(PeakGeoAPI.openImm f).bsmooth.flat,PeakGeoAPI.orientation f⟩
  have vecway := lr.left (R.meadowOp _) (rep tv)
  have landway := (CurrentUnit.canal f (CurrentUnit.spools f (dry_unit X)) y (rep td)).trans
    (vecway.trans (rr.right x (rep ts)))
  exact (landway.push hu (rises_land b g)).trans
    (vecway.push (b := u ≫ b.deck.vRaw) hu rfl).symm

end Lake
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
