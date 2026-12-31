module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.VLoom
public import OAI.NumberTheory.Langlands.AG.Cup.Probe.Receipt
import OAI.NumberTheory.Langlands.AG.Excess

/-!
Trim probe unchanged under stage raising.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R)
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
    [ChartChow R.k] [Good (pt R.k)]
variable {a t m l n : ℕ} {X : Space R.k}

variable {S} [ArenaLaws R] [TrimOrientLaws R] [S.Hall] [ChartDimAPI R.k] [ECyAPI R.k]
    {X' : Space R.k} {f : X ⟶ S.trim m} {m' : ℕ} {f' : X' ⟶ S.trim m'} {i : X' ⟶ X}
    {hm : (m:ℕ∞) ≤ m'} (t : IsPullback f' i (S.lowerTrim hm) f)
open Cup GD

variable [ChernAPI R.k] {G : GD X} {G' : GD X'}

omit [ChainOrientation R.p R.k R.n R.E] [Good (pt R.k)] [ArenaLaws R] [TrimOrientLaws R] in
lemma spooled (p : PQPProper f) (ls : List G.lineR) (a : ℤ) (z : ECy X a) :
    Probe.hits (Probe.pull f (S.trimProbe m)) ls a z =
      RA.read (S.trimIntegral m ∘ₗ push f) (ECy.eval (𝟙 _) z) (ls.map G.stain).prod := by
  have T := hall_PQP (S:=S) m
  refine Probe.hits_read (p.rep.domain T) _ (fun _ x => ?_) _ _ _
  change (S.trimProbe m _ _) = _
  rw [trimProbe, LinearMap.comp_apply,LinearMap.comp_apply,ECy.eval_push p T.chart (.id_horiz _),
    Algebra.linearMap_apply,eq_ratCast,LinearMap.comp_apply]

lemma spool (p : PQPProper f) {a a' : ℤ} (d' : DimLE X' a')
    (d : a-a' = (R.jetDimens m : ℤ) - R.jetDimens m')
    (I : G'.Map G i) (ls : List G.lineR) (z : ECy X a) :
    Probe.hits (Probe.pull f' (S.trimProbe m')) (ls.map (linePull I)) a'
      (ECy.cap ((S.lowerTrimOrient hm).base t) a' z) =
    Probe.hits (Probe.pull f (S.trimProbe m)) ls a z := by
  have T := hall_PQP (S:=S) m
  have p' := p.base t.flip
  have cx := p.rep.domain T
  have cx' := p'.rep.domain (hall_PQP _)
  have := T.good
  have := cx.good
  have := cx'.good
  have r : ((ls.map (linePull I)).map G'.stain).prod = RA.pull i (ls.map G.stain).prod := by
    induction ls with
    | nil => simp
    | cons _ _ ih =>
      simp only [List.map_cons,List.prod_cons,stain_pull,map_mul,ih]
  rw [spooled p,spooled p',r,
    ECy.eval_cap cx.charted cx'.charted (cx'.rep cx.charted i) d'
      (d.symm ▸ ((S.strong_lowerTrimOrient hm).degree.base t)) cx.chart (.id_horiz _)]
  refine RA.read_pull _ _ _ ((S.lowerTrimOrient hm).base t) (fun x => ?_) _
  rw [LinearMap.comp_apply,← Op.eval_push_base _ (p.bproper cx.charted T.charted),
    trimIntegral_lower,LinearMap.comp_apply]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
