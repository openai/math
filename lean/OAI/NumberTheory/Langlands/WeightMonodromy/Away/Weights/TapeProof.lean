module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Tape
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.API
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Result
public import OAI.NumberTheory.Langlands.DiscriminantBound
import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Tuning.Venue
import OAI.NumberTheory.Langlands.WeightMonodromy.Vertical.Glue

/-!
# Building the weight tape
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

set_option autoImplicit false

open Vertical Real _root_.Filter Restr Incidence Timing PNT

private lemma need_of {K : GField} {p : Nat.Primes} {x : ℝ}
    (h : primes.L p ≤ x) : p ∈ need K x := by
  rw [mem_need, horizon]
  refine (h.trans (le_max_left _ 1)).trans ?_
  have a : 0 ≤ (K.d : ℝ) := by positivity
  have b := abs_nonneg (log (NumberField.rootDiscr K))
  exact le_trans (by linarith) (le_self_pow₀ (by linarith [le_max_right x 1]) (by decide))

private lemma late {f : Nat.Primes → Prop} (h : ∀ᶠ p in cofinite, f p) :
    ∀ᶠ T in atTop, ∀ p, T/2 ≤ primes.L p → f p := by
  have e : Set.Finite {p | ¬ f p} := h
  obtain ⟨x,hx⟩ := (e.image primes.L).bddAbove
  filter_upwards [eventually_gt_atTop (2*x)] with T ht
  intro p hp
  by_contra ne
  have : primes.L p ≤ x := hx ⟨p,ne,rfl⟩
  linarith

variable [DiscBound]

private lemma discr {cmp} {S} (t : Tower (ClosureHom.id ℚ) cmp S)
    (r : ℝ) (hr : 0 < r) :
    ∀ᶠ T in atTop, log (NumberField.rootDiscr (t.L (precision r T))) ≤ R T := by
  obtain ⟨a,b,h⟩ := t.logRD
  filter_upwards [precision_le _ hr, covers (|a| *r) (2*|a| +b)] with T ht hb
  rw [log_rootDiscr_eq]
  refine (h _).trans (le_trans ?_ hb)
  have := mul_le_mul (le_abs_self a) (add_le_add_left ht 1) (by positivity) (abs_nonneg _)
  linarith

public theorem tapeTheorem (I : IncidenceTheorem) (res : RestrictionThm) :
    TapeTheorem := by
  obtain ⟨c,hc⟩ := I
  obtain ⟨b,_,hb⟩ := res
  intro k _ _ _ Y ram ok good v hv
  have ft : Fit Y {v} := by
    refine ⟨Set.finite_singleton _, Set.singleton_nonempty _, ram, ?_⟩
    rintro _ rfl w hw
    cases FinPlace.p_injective (Subtype.ext hw)
    exact ⟨by simp, hv⟩
  obtain ⟨t⟩ := ft.tower (ClosureHom.id ℚ) ft
  obtain ⟨ap,an,ax⟩ := t.anchor_spec
  have ne : v.p ≠ t.anchor := fun e => ax (e ▸ t.test (v := v) rfl)
  let bad := insert t.anchor t.bad
  have late_bad : ∀ᶠ p in cofinite, p ∉ bad := by
    simp
  intro n d hn ε δ r he hd hr
  let s : Schedule := ⟨n,d,log v.q,δ,hn,by rw [v.q_rat]; exact primes.L_pos v.p,hd⟩
  filter_upwards [s.tuned he, discr t r hr, late good, late late_bad, covers (1+δ) 0,
    R_tendsto.eventually (eventually_ge_atTop c),
    R_tendsto.eventually (eventually_ge_atTop b),
    R_tendsto.eventually (eventually_ge_atTop (primes.L t.anchor)),
    R_tendsto.eventually (eventually_ge_atTop (primes.L v.p)),
    R_tendsto.eventually (eventually_ge_atTop (bad.card:ℝ))]
    with T ht hrd okT badT zT cT bT aT vT tT
  let s' : Tuning := ⟨s,T,ε,ht⟩
  let K := t.L (precision r T)
  let req : Request K K := ⟨le_rfl, need K (R T), ∅, t.anchor⟩
  have rd : Ready c b req bad s'.size :=
    ⟨⟨ap,t.clear _ _ an⟩, ht.fit, cT, bT, aT, Finset.Subset.refl _,
      fun p h => t.clear _ _ (fun g => h (Finset.mem_insert_of_mem g)), Finset.mem_insert_self ..,
      tT⟩
  have rr : R T ≤ 2*s'.size.R := by change R T ≤ 2*R T; unfold R; nlinarith
  have ven : s'.Venue v req bad := by
    refine ⟨rfl, t.over _, rd.unram, ?_,
      ⟨need_of vT, by simp [bad, ne, t.good v rfl], vT.trans rr⟩,
      need_of aT, ne⟩
    intro p hp
    have le : primes.L p ≤ R T := hp.2.trans (by simpa using zT)
    exact ⟨need_of le,badT _ ((le_max_left _ _).trans hp.1),le.trans rr⟩
  intro need
  obtain ⟨res⟩ := hb req rd.request need.Ω need.rate need.pos
  refine ven.tape res.valid (hc.full rd res.valid res.bounded hrd) Y (precision r T)
    ?_ ok (fun p h => okT p ((le_max_left _ _).trans h.1)) need
    ⟨res.completeC, res.D, res.abelD, res.measuredD, res.completeD, res.panel, res.rate_eq⟩
  intro x y h
  refine (t.fine _ x y ?_).1
  change K.proj ((ClosureHom.id ℚ).galMap x) = K.proj ((ClosureHom.id ℚ).galMap y)
  simpa only [ClosureHom.id_galMap_apply]

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
