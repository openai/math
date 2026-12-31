module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Lake.Floe.Bend
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Landing
public import OAI.NumberTheory.Langlands.AG.ECy.Cap

/-!
# Matching deposits
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}


open _root_.CategoryTheory AG Space Ordnance

variable {D : Ordnance S} {f : Fan S} (X : D.PeakBody f) {A B : R.Alg}

namespace Lake

variable (w : Floe X)
open ECy

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k]
variable [ChartDimAPI R.k] [ECyAPI R.k]


abbrev tide := ECy (Y X) (width X + 1)
abbrev high := X.farm.Current (S.dim + S.dim)

variable {X}
def Match (θ : high X) (z : tide X) : Prop :=
  pull w.look z = pull w.seek θ


omit [Orientation R.k] in
lemma obtain_match (θ : high X) : ∃ z, Match w θ z :=
  pull_surjective w.calm.charted w.shows w.look_open.etale w.size
    w.look_open.injective _

variable {w} {θ : high X} {z : tide X}

omit [Biv (Space R.k)] [Orientation R.k] [ECyAPI R.k] in
lemma Match.day (m : Match w θ z)
    {U : Space R.k} {i : U ⟶ Y X} (p : PQPChart i)
    (h : Set.range (ptMap i) ⊆ blue X) :
    PQPChart (i ≫ proj X) ∧ eval i z = eval (i ≫ proj X) θ := by
  obtain ⟨j,e⟩ := w.look_open.exists_lift i (by
    erw [range_ptMap_onSet]
    exact h.trans (fun _ => fun hx => w.window.blue hx))
  subst i
  have q : PQPChart j := ⟨p.domain,
    ChartedAPI.etale_of_comp p.etale w.look_open.etale⟩
  rw [Category.assoc]
  change PQPChart (j ≫ w.seek) ∧ _ = eval (j ≫ w.seek) θ
  exact ⟨q.comp w.seek_open.etale, by
    erw [← eval_pull w.look_open.etale q,m, eval_pull w.seek_open.etale q]⟩


variable [CycleAPI R.k] [FlatAPI R.k] [TotalChowAPI R.k] [CarrierAPI R.k]

lemma Match.pour (m : Match w θ z) (b : Bridge X)
    (k : X.farm.Fertile (S.dim+S.dim)) :
    pull w.bare (b.deck.fall z (width X)) =
      pull w.skim (X.farm.deposit _ θ) := by
  let op := eulerAt X.farm.param.sec X.farm.spIncl
  have c := CarrierAPI.carries w.closed
  have cut := k.range.ge
  have rank : (QC.unit X.farm.space).HasRank 1 := (QC.Line.one _).isLine
  let sq := (melt_cart X).flip
  have e : op.base sq = eulerAt b.deck.timeSec b.deck.spIncl :=
    eulerAt_base rank _ c cut sq
  have n : op.HasDegree (width X + 1 - width X) := by
    rw [add_sub_cancel_left]
    exact eulerAt_degree rank _ c cut
  have a := (PQPProper.of_closedImm w.sp X.sound.charted w.closed).rep
  have d := (PQPProper.of_closedImm w.cube w.calm.charted w.melts).rep
  erw [Deck.fall,← e]
  refine (pull_cap w.calm.charted w.cube w.shows w.cooled d w.size_ice
     (n.base sq) w.look_open.etale w.bare_sq z).trans
    (Eq.trans ?_ (pull_cap X.sound.charted w.sp w.shows w.cooled a w.dimSp n
      w.seek_open.etale w.skim_sq θ).symm)
  erw [Op.base_base,m]
  rfl

end Lake
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
