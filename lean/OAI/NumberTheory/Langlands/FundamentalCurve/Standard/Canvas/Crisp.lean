module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.WordStep
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.PhaseConstruction

/-!
# Clopen support of placement phases
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas

open Classical Shadow Shape CategoryTheory

variable {k : Type} [Field k] (C : Canvas k)

/-- Middle-to-right arrow. -/
abbrev lane (S : Cof) : C.Arrow (mid S) (right S) :=
  arrow C.K (Set.Subset.refl _) 1 1

variable {C}

namespace Events.Signal

variable {E : C.Events} {i : Shape} {S : Cof} (a : E.Signal i S)

theorem idem {d} (m : E.reg S d) : a.elt d * a.elt d = a.elt d :=
  C.injective _ (by rw [map_mul, a.read m, a.tests.idem m])

theorem crisp (w) (h : ∀ {d}, E.reg S d → ∃ x ∈ (C.stage i).word w, C.read i x = a.u d) :
    (C.stage i).Crisp a.value := by
  refine ⟨w, fun p q j => a.eq fun d m e => a.here q d m ?_⟩
  obtain ⟨x,xw,hx⟩ := h m
  have : x = a.elt d := C.injective _ (hx.trans (a.read m).symm)
  subst x
  exact mt (j _ xw (a.idem m)).mpr e

end Events.Signal

namespace Lab

variable {L : C.Lab} {R S T : Cof}

theorem Flag.crisp_value (a : L.Flag S T) (ha : S.val ⊆ T.val)
    (f : C.Arrow (mid R) (right S)) (p : C.Plan f) :
    (C.stage (mid R)).Crisp (a.value ha f p) :=
  (a.signal ha f p).crisp _ (a.mixed ha f p)

variable (h : C.Solid) (ha : S.val ⊆ T.val) (a b c : L.Flag S T)
theorem edge_eq_relative {w} (r : L.toEvents.Pair T a.i b.i a.u b.u w) :
    edge h ha a b = (relative h ha a b r).value := by
  refine ContinuousMap.ext fun x =>
    (C.dense _ (C.trans (C.lane S)).plan).induction_on x
      (isClosed_eq (by fun_prop) (by fun_prop)) fun y => ?_
  erw [edge_value, relative_value]

theorem edge_one (e : ∀ d, L.reg T d → a.u d = b.u d) :
    edge h ha a b = 1 := by
  refine ContinuousMap.ext fun x =>
    (C.dense _ (C.trans (C.lane S)).plan).induction_on x
      (isClosed_eq (by fun_prop) (by fun_prop)) fun y => ?_
  erw [edge_value]
  unfold Flag.value
  rw [Events.Signal.same (b := b.signal ha _ _) _ (fun d j =>
    congrArg (fun x => C.d.move _ (C.profile x _)) (e d j)), mul_inv_cancel]
  rfl

theorem edge_mul :
    edge h ha a b * edge h ha b c = edge h ha a c := by
  refine ContinuousMap.ext fun x =>
    (C.dense _ (C.trans (C.lane S)).plan).induction_on x
      (isClosed_eq (by fun_prop) (by fun_prop)) fun y => ?_
  erw [ContinuousMap.mul_apply, edge_value, edge_value, edge_value, mul_assoc, inv_mul_cancel_left]

private theorem crisp_of_ne (n : a.i ≠ b.i) :
    (C.stage (right S)).Crisp (edge h ha a b) := by
  obtain ⟨_,r⟩ := L.pair a.stock b.stock n T
  rw [edge_eq_relative h ha a b r]
  exact (relative h ha a b r).crisp _ (L.write_ratio h ha a b r)

open Cardinal in
theorem crisp_edge : (C.stage (right S)).Crisp (edge h ha a b) := by
  by_cases e : a.i = b.i
  · obtain ⟨z,nz⟩ := L.fresh h S {a.i} (by
      rw [mk_singleton]; exact one_lt_aleph0.trans (aleph0_lt_continuum.trans C.pool.large))
    let c := z.weaken (R := T) ha
    have n : a.i ≠ c.i := Ne.symm nz
    have m : c.i ≠ b.i := by rw [← e]; exact n.symm
    rw [← edge_mul h ha a c b]
    exact ((crisp_of_ne h ha a c n).prod (crisp_of_ne h ha c b m)).post (fun p => p.1 * p.2)
  · exact crisp_of_ne h ha a b e

end Lab
namespace Baton

variable (b : C.Baton)

theorem crisp {i j} (f : C.Arrow i j) (p : C.Plan f) :
    (C.stage i).Crisp (b.phases.val f p) := by
  cases i <;> cases j <;> try exact False.elim f.base.base.ok
  all_goals try exact Stage.Crisp.const _
  · exact Lab.Flag.crisp_value ..
  · exact Lab.crisp_edge b.solid ..

theorem val_id {S} (p : C.Plan (i := right S) (𝟙 _))
    (fix : C.rm _ p (b.anchor S).i = (b.anchor S).i) :
    b.phases.val _ p = 1 := by
  refine Lab.edge_one b.solid _ _ _ fun d j => ?_
  let x := (b.anchor S).u d
  have ui := b.lab.unary (b.anchor S).stock S
  change C.d.move (C.rm _ p) (C.D.sc.tr 1 x) = x
  rw [C.D.sc.tr_one (ui.hard j).rat]
  exact (C.d.move_congr (q := 1) (ui.mem j) (by simpa using fix)).trans (C.d.move_one x)

end Baton
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas
