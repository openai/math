module

public import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitPersistence
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI
public import OAI.NumberTheory.Langlands.BraidPersistence
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalCoordinates
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.PlaceAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateValue

/-! Persistence proofs. -/

public section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith Set _root_.MeasureTheory

namespace ArithmeticIntersections.Arith.Map

variable [EvalMPAPI] {R S : Arith} (m : Map R S) {v : R.Place} {w : S.Place}
  (he : m.place v = w)
include he

theorem trace_eval (e : w.Eval) (X : R.C) :
    (m.eval v w e).trace X = e.trace (m.c X) := by
  funext t
  rw [Place.Eval.trace, Place.Eval.trace, m.eval_len he]
  exact e.isState.iso (m.reduceIso he _ _ X)

theorem point_eval [_root_.OAI.NumberTheory.Langlands.FundamentalCurve.EvalPointKit R] [_root_.OAI.NumberTheory.Langlands.FundamentalCurve.EvalPointKit S] (e : w.Eval) :
    (m.eval v w e).point = e.point.restrict m := by
  ext X
  change _ = e.point (m.c X)
  rw [Place.Eval.point_apply, Place.Eval.point_apply, Place.Eval.slope, Place.Eval.slope,
    m.trace_eval he]

private theorem onto : Function.Surjective (m.eval v w) := by
  intro e
  by_contra! hn
  have hc := (isCompact_range (m.continuous_eval v w)).isClosed
  have hp := hc.isOpen_compl.measure_pos v.law ⟨e,fun ⟨x,hx⟩ => hn x hx⟩
  rw [← (m.eval_mp he).measure_preimage hc.measurableSet.compl.nullMeasurableSet] at hp
  simp at hp

end ArithmeticIntersections.Arith.Map


namespace FundamentalCurve.Tower

open Level

variable [HaveRestoration] [SpectrumPersistenceAPI]
    {B B' : Base} [B.Valid] [B'.Valid]
    (T : Tower B) [T.Valid] [SecondCountableTopology T.K]
    {m : Map B.R B'.R} [(T.map B' m).Valid]
    (h : m.Strong) (hp : B.Preserves B' m)

omit [HaveRestoration] [(T.map B' m).Valid] in
private theorem stab (L : T.Level) (x : L.Pt) (z : L.Z) :
    let y := (L.persistent h hp).liftPt x
    (TimeGroup.map (L.isoMap B' m : L.K →ₜ* (L.map B' m).K)) z • y = y ↔ z • x = x :=
  by simpa only [(L.persistent h hp).lift_smul] using!
      ((L.persistent h hp).injective.eq_iff (a := z • x) (b := x))

variable [CompactPersistenceAPI] [EvalMPAPI] [EvalPointKit B.R] [EvalPointKit B'.R]

private theorem lifts (L : T.Level) (v) (e : (B'.compact v).Eval) :
    (L.persistent h hp).liftPt (L.compactPt v (m.eval (B.compact v) _ e)).pt =
      ((L.map B' m).compactPt v e).pt := by
  rw [(L.persistent h hp).liftPt_eq]
  change (L.compactPt _ _).point = L.D.pullSpec _ m (((L.map B' m).compactPt v e).point)
  rw [point_compactPt, point_compactPt, tangent, m.point_eval (hp.keepCompact h v)]
  exact ((L.persistent h hp).ambient e.point).symm


include h hp in
private theorem prime_iff (p) (e : B'.P.Eval p) (z : T.Z) :
    z ∈ ((T.map B' m).primePt p e).D ↔
      z ∈ (T.primePt p (m.eval (B.compact (some p)) _ e)).D := by
  let L := (full : T.Level)
  let x := L.compactPt (some p) (m.eval _ _ e)
  let y := (L.map B' m).compactPt (some p) e
  let z' : (L.map B' m).Z := z
  let z₀ : L.Z := z
  change z' • y = y ↔ z₀ • x = x
  rw [← CompactPt.pt_injective.eq_iff, ← CompactPt.pt_injective.eq_iff (a := z₀ • x),
      CompactPt.pt_smul, CompactPt.pt_smul]
  rw [show y.pt = (L.persistent h hp).liftPt x.pt from (T.lifts h hp ..).symm]
  exact T.stab h hp L x.pt z


include h hp

omit [SpectrumPersistenceAPI] [SecondCountableTopology T.K]
    [CompactPersistenceAPI] [EvalMPAPI] [EvalPointKit B.R] [EvalPointKit B'.R] h hp in
private theorem retained (q : LieQuotient T.K) (p) :
    p ∈ (T.restored q).retained ↔ ∀ e k, (1, k) ∈ (T.primePt p e).D → q.proj k = 1 := by
  rw [mem_restored]
  refine ⟨fun g e => g _ (T.rational_primePt p e), ?_⟩
  intro g x hx
  obtain ⟨e,rfl⟩ := show x ∈ range (T.primePt p) by rw [range_primePt]; exact hx
  exact g e

private theorem good_iff (q : LieQuotient T.K) (p) :
    p ∈ (T.restored q).retained ↔ p ∈ ((T.map B' m).restored q).retained := by
  rw [retained, retained]
  refine ⟨fun g e k hk => g _ k ((T.prime_iff h hp p e _).mp hk), ?_⟩
  intro g e k hk
  obtain ⟨e,rfl⟩ := m.onto (hp.keepCompact h (some p)) e
  exact g e k ((T.prime_iff h hp p e _).mpr hk)


theorem orbitPersistence : T.OrbitPersistence h hp where
  stabilizer := T.stab h hp
  lifts := T.lifts h hp
  onto L v := by
    ext y
    constructor
    · rintro ⟨e,rfl⟩
      obtain ⟨e,rfl⟩ := m.onto (hp.keepCompact h v) e
      exact ⟨e, (T.lifts h hp L v e).symm⟩
    · rintro ⟨e,rfl⟩
      exact ⟨_, T.lifts h hp L v e⟩
  restore q := by
    have ext : ∀ {a b : PrimeMotion B'.P q.G}, a.retained = b.retained → a.h = b.h → a = b := by
      rintro ⟨_,_⟩ ⟨_,_⟩ rfl rfl; rfl
    refine ext (Set.ext (T.good_iff h hp q)) ?_
    funext p e
    change (T.restored q).h p _ = _
    by_cases he : p ∈ (T.restored q).retained
    · rw [restored_h _ _ he, restored_h _ _ ((T.good_iff h hp q p).mp he)]
      have g := (T.mem_restored q p).mp he
      apply g.displacement_eq (T.rational_primePt ..)
      refine (T.prime_iff h hp p e _).mp ?_
      have h' := ((T.map B' m).primePt p e).displacement_mem
      rw [rational_primePt] at h'
      exact h'
    · have he' := (T.good_iff h hp q p).not.mp he
      rw [mem_restored] at he he'
      unfold restored
      simp only [ite_eq_right he, ite_eq_right he']

end FundamentalCurve.Tower
end OAI.NumberTheory.Langlands
