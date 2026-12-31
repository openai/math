module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.WrittenPitch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Circle
public import OAI.NumberTheory.Langlands.LWireBasic

/-!
# Proof of the explicit family characterization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open Standard ArithmeticIntersections Arith TimeGroup Jet Filter Real
open scoped Ac

private theorem tr_uniform {G : Ground} {A : Arena G} {M : Type} [AddCommGroup M]
    {s : Scores A M} [s.Laws] {x} (h : s.rat x)
    (ε : ℝ) (pos : 0 < ε) :
    ∃ δ > 0, ∀ t u, dist t u < δ →
      s.rank (s.tr (time G t) x - s.tr (time G u) x) < ε := by
  have c : Continuous (time G) := continuous_id.prodMk continuous_const
  have lim : Tendsto (time G) (nhds 0) (nhds 1) := c.continuousAt
  obtain ⟨δ,d,k⟩ := Metric.eventually_nhds_iff.mp
    (lim.eventually ((s.tendsto_tr h).eventually (gt_mem_nhds pos)))
  refine ⟨_, d,fun t u e => ?_⟩
  rw [← sub_add_cancel t u,time_add,s.tr_mul _ _ h,
    ← s.tr_sub _ (s.rat_tr _ h) h,s.rank_tr _ (s.rat_sub (s.rat_tr _ h) h)]
  exact k (by simpa [Real.dist_eq] using e)

variable [SingleLevelActionAPI] [ResolutionAPI false]
variable {B : Base} [B.Valid] [B.R.Ambient] (gp : GraphPitch B)
  {X Y : B.R.NG} {f : ℝ → Mor X Y}
  (T : Tower B) [T.Valid] [SecondCountableTopology T.K]
  [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
  [T.WireTransition] {S : Retained} (cs : Sᶜ.Finite)

local notation "s" => T.low.wires.score
local notation "clk" => time T.low.ground
include cs gp

private theorem atZero [TangentAPI] (w : Written S f) :
    Standard.Allowed s T.low.circles S True (f 0) ∧ ∀ t, f t = T.low.arrowTr (clk t) (f 0) := by
  obtain ⟨m,k⟩ := graph_horizontal T cs gp w
  have r := (T.low.wireRat_iff _).mpr ⟨w.rat 0,m⟩
  have lo (p) : ∃ c : ℝ, (p ∈ S → c = 0) ∧
      ∀ x, T.low.circles.over p x → c ≤ (s).depth x (f 0) := by
    obtain ⟨c,_,z,b⟩ := w.depth p
    refine ⟨-c,fun hp => by rw [z hp,neg_zero],fun x h => ?_⟩
    obtain ⟨e,rfl⟩ := T.low.over_iff.mp h
    simpa using! (b 0 e).trans_eq (T.low.wire_eval r p e).1.symm
  refine ⟨⟨r, ?_, fun _ p => (lo p).imp fun _ h => h.2⟩,fun t => ?_⟩
  · intro p x hp hx
    obtain ⟨c,z,b⟩ := lo p
    simpa [z hp] using b x hx
  · change B.R.ng.map (f t) = B.R.ng.map (T.low.arrowTr _ _)
    exact Mor.graph_injective ((k (clk t)).trans
      (WireTransition.arrowTr_graph T.low r (clk t)).symm)

variable [MotionAPI] [SetupAPI]

private theorem writes
    (g : Standard.Allowed s T.low.circles S True (f 0))
    (eqn : ∀ t, f t = (s).tr (clk t) (f 0)) : Written S f := by
  have r (t) : T.low.WireRat (f t) := by rw [eqn t]; exact (s).rat_tr _ g.rat
  have lo (p : Nat.Primes) : ∃ c : ℝ, 0 ≤ c ∧ (p ∈ S → c = 0) ∧
      ∀ t (e : Evaluations B p), ↑(-c * exp t) ≤ e.depth (B.R.ofNG X) (B.R.ofNG Y) (f t) := by
    obtain ⟨c,n,z,h⟩ : ∃ c : ℝ, 0 ≤ c ∧ (p ∈ S → c = 0) ∧
        ∀ x, T.low.circles.over p x → ↑(-c) ≤ (s).depth x (f 0) := by
      by_cases hp : p ∈ S
      · exact ⟨0,le_rfl,fun _ => rfl,fun _ hx => by simpa using g.retained hp hx⟩
      obtain ⟨c,b⟩ := g.bounded trivial p
      refine ⟨max 0 (-c), le_max_left .., fun k => (hp k).elim,
        fun x hx => le_trans ?_ (b x hx)⟩
      exact EReal.coe_le_coe (neg_le.mp (le_max_right ..))
    refine ⟨c,n,z,fun t e => ?_⟩
    apply le_trans _ (T.low.wire_eval (r t) p e).1.le
    rw [eqn t,(s).depth_tr _ _ g.rat,mul_comm,EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left
      (h _ (T.low.circles.action (T.low.center_over e) _))
      (EReal.coe_nonneg.mpr (exp_pos t).le)
  refine ⟨fun t => ((T.low.wireRat_iff _).mp (r t)).1, ?_, ⟨B.arrowHeight (f 0), ?_⟩,
    lo, horizontal_pitch cs gp ((T.low.wireRat_iff _).mp (r 0)).2 ?_ ?_⟩
  · intro ε pos
    obtain ⟨δ,d,k⟩ := tr_uniform g.rat ε pos
    exact ⟨δ,d,fun t u e => by rw [eqn t,eqn u]; exact k t u e⟩
  · intro t
    rw [eqn t,mul_comm]
    exact ((s).height_tr _ g.rat).le
  · intro z
    unfold pathOf
    have : clk z.1.toAdd = z := Prod.ext rfl (T.scalar_unique.allEq ..)
    rw [eqn z.1.toAdd,this]
    exact WireTransition.arrowTr_graph T.low g.rat z
  · intro p hp e t
    obtain ⟨c,_,z,b⟩ := lo p
    simpa [z hp] using b t e

variable [TangentAPI]

theorem written_iff : Written S f ↔
    Standard.Allowed s T.low.circles S True (f 0) ∧ ∀ t, f t = T.low.arrowTr (clk t) (f 0) :=
  ⟨atZero gp T cs, fun ⟨a,b⟩ => writes gp T cs a b⟩

variable [T.ApertureRules] [T.Sized] [T.Fabric]

private theorem describes (w : B.pool.Word) (f : ℝ → Mor w.baseObj w.baseObj)
    (h : Written S f) :
    (∃ x, T.Tells S w f x) ∧
      ∀ x, T.Tells S w f x → x ∈ (T.right.stage S).bg w.rows := by
  obtain ⟨a,b⟩ := (written_iff gp T cs).mp h
  have ok : T.right.OK S (B.put w (f 0)) :=
    (Standard.Allowed.pres (T.low.frame_good.pres w)).mpr a
  have mem := T.low.frame_good.mem w (f 0)
  have e : T.right.profile (B.put w (f 0)) = fun t => B.put w (f t) := by
    funext t
    rw [b t]
    exact (T.low.frame_good.pres w).tr (clk t) a.rat
  obtain ⟨x,k⟩ := (Fabric.good (T := T)).tracks ok mem
  have i := k.reads
  rw [e] at i
  refine ⟨⟨x,i⟩, fun y r => ?_⟩
  have j : T.right.Tracks S w.rows (B.put w (f 0)) y :=
    ⟨ok,mem, by rw [e]; exact r⟩
  exact j.bg

omit cs

theorem familyReading : T.FamilyReading where
  horizontal _ cs _ _ _ := written_iff gp T cs
  compatible _ cs w f h := (describes gp T cs w f h).1
  background S cs w x := by
    refine ⟨fun hx => ?_, fun ⟨f,h,b⟩ => (describes gp T cs w f h).2 x b⟩
    have t := (T.right.bg S _ _).mp hx
    obtain ⟨y,ey⟩ := T.low.frame_good.exists_put w t.mem
    have oy : T.right.OK S (T.low.frame.put w y) := by rw [ey]; exact t.ok
    have a : Standard.Allowed s T.low.circles S True y :=
      (Standard.Allowed.pres (T.low.frame_good.pres w)).mp oy
    let f : ℝ → Mor w.baseObj w.baseObj := fun u => T.low.arrowTr (clk u) y
    have zero : f 0 = y := (s).tr_one a.rat
    have i : T.right.profile (T.right.origin S x) = fun u => B.put w (f u) := by
      rw [← ey]
      exact funext fun u => (T.low.frame_good.pres w).tr (clk u) a.rat
    have r := t.reads
    rw [i] at r
    refine ⟨f, (written_iff gp T cs).mpr ?_,r⟩
    rw [zero]
    exact ⟨a,fun _ => rfl⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
