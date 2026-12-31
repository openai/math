module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.WirePlug
public import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.Priced
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Compress

/-!
# Route horizontal signals to stable vectors

After amplification any horizontal bundle fits a wire. Thus any signal
amplifies to a wire signal with the same cross costs against all test
signals. This constructs stable vectors also for horizontal bundles,
with an echo (inner product rule).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith Forms _root_.CategoryTheory
open scoped Ac InnerProductSpace

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
  (L : T.Level) {A C : CommAlgCat.{0} B.k} [L.CoreScores]

/-- Prices and wire availability. -/
class Routes : Prop where
  prices : Signal.Prices L.scalarHom
  wire (X) : 0 < L.wires.size X → (L.wires.meter X).Priced
  rank (r : ℝ) : 0 < r → ∃ X, L.wires.size X = r
  compress : L.Compress

attribute [instance] Routes.prices

variable {L} [Points B.k]

/-- A wire reproduces the cross profile and price of a signal. -/
structure Proxy (x : Signal L.scalarHom A) (p : L.Port A) : Prop where
  good : p.signal.Good
  cost : p.signal.q = x.q
  cross {D} {y : Signal L.scalarHom D} (hy : y.Good) (a b) :
    p.signal.cross y a b = x.cross y a b

omit [SecondCountableTopology T.K] [L.CoreScores] in
lemma Port.proxy (p : L.Port A) (hp : p.signal.Good) : Proxy p.signal p where
  good := hp
  cost := rfl
  cross _ _ _ := rfl

open Classical in
/-- Stable vector of a signal. -/
def route (L : T.Level) [L.CoreScores] : EchoFn L.scalarHom L.St :=
  fun x => if h : ∃ p, Proxy x p then h.choose.vector else 0

attribute [local instance] InnerProductSpace.complexToReal

variable [Points.HeightAPI B.k] [L.Routes]

lemma exists_proxy_match {x : Signal L.scalarHom A} (hx : x.Good) :
    ∃ p, Proxy x p ∧ ∃ z : L.H.Bundle, 0 < z.rank ∧
      (x.left z).Matches p.signal (𝟙 _) := by
  obtain ⟨X, hr⟩ := Routes.rank (L := L) _ hx.pos
  obtain ⟨Z, rz, e, he⟩ := (Routes.compress (L := L)).fit x.carrier X <|
    hr.symm.trans ((L.wire_rank_size X).symm.trans (L.wire_rank X))
  let z := L.wire Z
  have hz : 0 < z.rank := lt_of_lt_of_eq zero_lt_one ((L.wire_rank Z).trans rz).symm
  let y := x.left z
  let Y := X ⊗ₒ Z
  let p : L.Port A := ⟨Y, (y.replace _ e).act⟩
  have hy : y.Good := hx.left hz
  have hp : p.signal.Good := hy.replace _ e he.hom.rat
  have match_y : y.Matches p.signal (𝟙 _) := y.replace_matches _ e he.hom.rat
  refine ⟨p, ⟨hp, RatPSD.ext (fun a => ?_), ?_⟩, z, hz, match_y⟩
  · exact (hy.q_replace _ e he.hom.rat _).trans (hx.q_left hz _)
  · intro D w hw a b
    rw [← hx.cross_spect₁ hw hz]
    simpa only [Phi.map_id] using! hy.cross_matches hw hp match_y a b

lemma exists_proxy {x : Signal L.scalarHom A} (hx : x.Good) : ∃ p, Proxy x p := by
  obtain ⟨p,hp,-⟩ := exists_proxy_match hx
  exact ⟨p,hp⟩

lemma route_spec {x : Signal L.scalarHom A} (hx : x.Good) :
    ∃ p, Proxy x p ∧ L.route x = p.vector := by
  rw [route, dite_eq_left (exists_proxy hx)]
  exact ⟨_, (exists_proxy hx).choose_spec, rfl⟩

lemma Port.out_q (p : L.Port A) (hp : p.signal.Good) :
    (L.wires.meter p.wire).q p.out = p.signal.q := by
  obtain ⟨_, _⟩ := Routes.wire _ (p.out_pos hp)
  refine RatPSD.ext (fun a => ?_)
  exact ((L.through_plug _).q hp.rat (fun _ => rfl) a).trans (one_mul _)

variable [L.Stable]

lemma Port.inner (p : L.Port A) (q : L.Port C) (hp : p.signal.Good) (hq : q.signal.Good)
    (a b) : ⟪p.vector a, q.vector b⟫_ℝ = p.signal.cross q.signal a b := by
  obtain ⟨σ, hgood, he, hl, hr⟩ := p.joint q
  let t : L.Port _ := ⟨_, σ⟩
  have ht := hgood (hp.tensor hq)
  refine (L.wireStable.inner (p.out_pos hp) (q.out_pos hq)
    (p.out_rat hp) (q.out_rat hq) (t.out_rat ht) _ _ hl hr a b).trans ?_
  erw [t.out_q ht]
  have eq : t.signal.q = (p.signal.tensor q.signal).q :=
    RatPSD.ext (fun _ => by simpa using! he.q (hp.tensor hq) ht _)
  rw [eq]
  rfl

lemma Proxy.inner {x : Signal L.scalarHom A} {y : Signal L.scalarHom C} {p q}
    (hp : Proxy x p) (hq : Proxy y q) (hx : x.Good) (hy : y.Good)
    (a b) : ⟪p.vector a, q.vector b⟫_ℝ = x.cross y a b := by
  rw [p.inner q hp.good hq.good, hp.cross hq.good, hx.cross_comm hq.good,
    hq.cross hx, hy.cross_comm hx]

variable (L) in
lemma route_echo : Echo L.route where
  inner hx hy _ _ := by
    obtain ⟨p, hp, eq⟩ := route_spec hx
    obtain ⟨q, hq, eq'⟩ := route_spec hy
    rw [eq, eq']
    exact hp.inner hq hx hy _ _
  bound hx _ := by
    obtain ⟨p, hp, eq⟩ := route_spec hx
    rw [eq, ← hp.cost, ← p.out_q hp.good]
    exact L.wireStable.bound (p.out_pos hp.good) (p.out_rat hp.good) _
  turn hx _ := by
    obtain ⟨p, hp, eq⟩ := route_spec hx
    rw [eq]
    exact L.wireStable.turn (p.out_pos hp.good) (p.out_rat hp.good) _

lemma Port.eq_route (p : L.Port A) (hp : p.signal.Good) :
    p.vector = L.route p.signal := by
  obtain ⟨q, hq, eq⟩ := route_spec hp
  rw [eq]
  ext a
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  have pp := p.proxy hp
  rw [inner_sub_right, inner_sub_left, inner_sub_left, pp.inner pp hp hp, hq.inner pp hp hp,
    pp.inner hq hp hp, hq.inner hq hp hp, sub_self]

lemma via_port {x : Signal L.scalarHom A} (hx : x.Good) :
    ∃ p : L.Port A, p.signal.Good ∧ L.route x = L.route p.signal ∧ x.q = p.signal.q := by
  obtain ⟨p, hp, eq⟩ := route_spec hx
  exact ⟨p, hp.good, eq.trans (p.eq_route hp.good), hp.cost.symm⟩

lemma Proxy.eq_route {x : Signal L.scalarHom A} {p} (hp : Proxy x p) (hx : x.Good) :
    L.route x = L.route p.signal := by
  ext a
  exact L.route_echo.eq_of_cross hx hp.good (fun hz _ => (hp.cross hz ..).symm)
