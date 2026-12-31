module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Replica
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagActual
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagonalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ChamberReplica
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic
import OAI.NumberTheory.Langlands.RankPP.Transport

/-! Replica bound by transfer from chambers. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open ArithmeticIntersections Arith
open scoped Ac

namespace WinRead

variable {C : Ac.{0}} [Tensor C] {S : WireSys C}

public theorem chamber_replica_gap [RankQuotients.{0}] [EvalSimplex]
    {R : Arith} {v : R.Place} (e : v.Eval) (s : Specialization v) {F : TFun C R.B}
    (f : S.Emb (R.wireOver F)) {d : ℝ} (hd : 0 ≤ d)
    (g : (chamber e s f d).Good d)
    {X} (x : (chamber e s f d).pred X) :
    (chamber e s f d).ScalarGap d x := by
  unfold ScalarGap
  rcases (S.mass_nonneg X).eq_or_lt with h|h
  · rw [← h, mul_zero]
    exact gap_nonneg ..
  have hx := g.rk_le x
  rw [max_eq_left hd] at hx
  have hm := rank_map_wire f X
  rw [← hm] at h hx ⊢
  refine (e.replica_gap (F X) h hd x hx).trans ?_
  rw [← (e.chamber (-d) 0).gap_map_hom (F.mul X X)]
  exact (congrArg₂ (gap (α := (e.chamber (-d) 0).pred (F (X ⊗ₒ X))))
    ((e.chamberTensor (-d) 0).pull_cyl F X x)
    ((e.chamberTensor (-d) 0).pull_lcyl F X x)).ge

variable {p q : WinRead S} {X : C} {d : ℝ}

private theorem cylinder_core (t : PPTrial S.pred ℝ X) :
    ∃ c b : PPTrial S.pred ℝ (X ⊗ₒ X), ∀ p : WinRead S, p.Good d →
      p.trial c id id = p.ten.cyl X (p.trial t id id) ∧
      p.trial b id id = p.ten.lcyl X (p.trial t id id) := by
  let c : PPTrial S.pred ℝ (X ⊗ₒ X) :=
    t.renameAlong (tRight X) (Sum.map (fun x => S.ten.cyl X x) id)
  refine ⟨c,c.map (tBraid X X).hom, fun p hp => ?_⟩
  have hc : p.trial c id id = _ :=
    hp.trial_cyl t (fun x => S.ten.cyl X x) id id (fun _ _ => rfl) id
  refine ⟨hc, ?_⟩
  rw [trial_map, hc]
  rfl

private theorem gap_core (h : p.Same q) (t u : PPTrial S.pred ℝ X) :
    gap (p.trial t id id) (p.trial u id id) = gap (q.trial t id id) (q.trial u id id) :=
  congrArg₂ _ (h t id id) (h (t.inf u) id id)

private theorem replica_core (h : p.Same q) (hp : p.Good d) (hq : q.Good d) (hr : q.Replica d)
    (t : PPTrial S.pred ℝ X) :
    p.ScalarGap d (p.trial t id id) := by
  obtain ⟨c,b,e⟩ := cylinder_core (d := d) t
  unfold ScalarGap
  rw [← (e p hp).1, ← (e p hp).2, gap_core h c b, (e q hq).1, (e q hq).2]
  have k : rk (p.trial t id id) = rk (q.trial t id id) := h t id id
  rw [k]
  have j (a : ℝ) :
      gap (p.trial t id id) (p.mark a X) = gap (q.trial t id id) (q.mark a X) :=
    gap_core h t (.mark a)
  rw [j]
  exact hr t id id

public theorem Same.replica (h : p.Same q) (hp : p.Good d) (hq : q.Good d) (hr : q.Replica d) :
    p.Replica d := by
  intro V I X t y a
  have e := replica_core h hp hq hr (t.rename (Sum.map y a))
  rw [trial_rename] at e
  exact e

end WinRead

public theorem HaveReplica.make [EvalSimplex] [DiagonalAPI] [HaveDiagActual] :
    HaveReplica where
  replica := by
    intros B _ _ T _ _ J _ y i hi z s hs
    obtain ⟨e,d,he,hd⟩ := T.exists_diagonal y
    obtain ⟨U,hz,ho,-,hU⟩ := Profile.Cell.exists_mem (z := z) Filter.univ_mem
    obtain ⟨ζ,rfl⟩ := ((d.lines i hi).address U hU).exists_eq
      (show z ∈ interior (U : Set T.Z) by rwa [ho.interior_eq])
    have h := d.evalLaws ζ
    have g := h.tangent.good s
    apply WinRead.Same.replica (WinRead.Same.symm (h.same s)) (((T.diagLaws hi).lines _).good s) g
    intro _ _ _ _ _ _
    exact WinRead.chamber_replica_gap _ _ _ hs g _

end OAI.NumberTheory.Langlands.FundamentalCurve
