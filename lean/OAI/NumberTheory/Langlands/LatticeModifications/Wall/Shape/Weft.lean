module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.GaugeTrim
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Warp
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Spool
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Pattern
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Galena

/-!
Raw-to-trim shift.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape

open Langlands

variable {R : Roster} (S : Shape R)
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
    [ChartChow R.k] [Good (pt R.k)]
variable {a t m l n : ℕ} {X : Space R.k}

variable [ChartDimAPI R.k] [ECyAPI R.k] [CycleAPI R.k] [ChartNormalization R.k]
variable [S.River] [S.Tidy] [S.Hall]

variable [AngleLaw R] [S.Cashmere] [S.WeightLaw] [S.OrbitLaw]

variable [TrimOrientLaws R] [ArenaLaws R] [ChernAPI R.k]
open Cup GD

variable [NeZero l] (h : S.Fits m l)

lemma bridge_shift :
    Shift (S.meter m) (S.rawDegree l) (.op (S.bridgeOp h)) 1 := by
  have c := River.bridge h
  refine ⟨Tether.valid_op c.rep (S.bridgeOp_degree h),
    fun s cx dx e => ((c.base s).dim cx (by omega)).2 dx,
    fun hx => hx.stable.preimage (S.bridgeMap h), ?_⟩
  intro X Y f p u s hx hy z
  have T := hall_PQP (S:=S) m
  have hf := PQPProper.of_closedImm hx.charted T.charted hx.closed
  obtain ⟨m',l',_,h',g,k⟩ := Cashmere.bolts (S:=S) l
  obtain ⟨X',Y',f',p',i,u',j,t,s',t',e⟩ := warp_frame s h' (h.le.trans g) (g.trans h'.le)
  obtain ⟨dx',ez⟩ := warp s t s' t' e (hf.rep.domain T) hx.dim rfl rfl rfl z
  have hf' := hf.base t.flip
  have cx' := hf'.rep.domain (hall_PQP _)
  rw [one_mul, pattern_unique hy (S.weight _) (k _ g)]
  change (opal h' g).mass p (ECy.cap ((S.bridgeOp h).base s) _ z) = _
  rw [opal_at _ _ hy t',ez,
    Pension.cap (gratuity_ok _ g hy t') s' cx'.charted dx' hf']
  exact spool t hf dx' rfl (((S.street m).restrict f).restrictMap i) [] z

variable [FlatAPI R.k] [EulerAPI R.k] [CarrierAPI R.k]

lemma meterLaw (fresh : ∀ m : ℕ, (S.street m).Fresh) : S.MeterLaw := by
  constructor
  intro m l _ h
  have b := S.bridge_shift h
  have T := hall_PQP (S:=S) m
  refine ⟨⟨T.charted,fresh m,?_,?_,?_⟩,b⟩
  · intro X f hx z hz
    have s := pb.isPullback (S.bridge h) f
    have c := (River.bridge h).base s
    have hy : Thin (S.gd l) (S.overhead l) (pb.fst (S.bridge h) f) :=
      ⟨c.charted hx.charted,b.dim s hx.charted hx.dim rfl,ChartedAPI.closed_base hx.closed s.flip,
        by rw [s.range_ptMap]; exact b.stable hx⟩
    rw [← one_mul ((S.meter m).mass f z),← b.weigh s hx hy z]
    exact (S.weight l).valid.nonneg hy (c.cap_effective hx.charted hx.dim (by omega) z hz)
  · intro X Y f hx g hg hy z
    have px := PQPProper.of_closedImm hx.charted T.charted hx.closed
    have py := PQPProper.of_closedImm hy.charted hx.charted hg
    exact congrArg (S.trimProbe m _) (ECy.push_comp py px z).symm
  · intro p _ _ _ X Y Y' f H hx dx _ q he hc j j' hi hj z
    have cx := hx.proper.rep.domain T
    have pj := PQPProper.of_closedImm hi.thin.charted hx.charted hi.closed
    have pj' := PQPProper.of_closedImm hj.thin.charted hx.charted hj.closed
    have r := (ProjLine.O1 _).isLine.pull (q ≫ perfection.proj p _)
    simp only [meter, trimProbe,LinearMap.comp_apply,ECy.push_comp pj hx.proper,
      ECy.push_comp pj' hx.proper, ECy.eval_push hx.proper T.chart (.id_horiz _),
      galena r _ cx hi.thin.charted hi.thin.dim hi.closed hi.range.symm.subset,
      galena r _ cx hj.thin.charted hj.thin.dim hj.closed hj.range.symm.subset]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
