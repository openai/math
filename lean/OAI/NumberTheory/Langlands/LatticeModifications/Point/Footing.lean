module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Floor
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Drifts
public import OAI.NumberTheory.Langlands.LatticeModifications.DriftApart

/-!
# Clear footing

A far lamp is attached to the distinguished seed patch up to a small
error. Distinctness forces separation in reduction from any stamp at
which we demand a high quote.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

open Terrain Supply Rates _root_.Filter _root_.Topology EN

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {b : Col} {f : Face} {t : Tuner}
  {D : Dress} {m : Micro}


open FieldSetup Scope Scope.Quake

section

variable {p : Nat.Primes} {l : S.Scope p} {q : l.Quake} {s : Bool}

structure Planted (x : q.Site s) (P : SeedPatch q s) (g : Offset S.n F) : Prop where
  label : x.label = P.root.addr g
  seed : SameReduction x.string (P.root.center.string s)

lemma Planted.match [HaveLocale] {x : q.Site s} {P} {g} (h : Planted x P g) (j) :
    x.MatchAt (P.mark j) (g⁻¹ * j,1) := by
  constructor
  · let := l.action
    change l.geometry.blur (MulOpposite.op 1 • l.geometry.shift _ _) 1 = P.root.addr j
    rw [l.geometry_OK.blur_one,MulOpposite.op_one,one_smul,h.label]
    change (Offset.adel (g⁻¹*j))⁻¹ • _ = _
    rw [Loupe.addr,Loupe.addr, ← mul_smul, map_mul, map_inv, mul_inv_rev, inv_inv,
        mul_inv_cancel_right]
  · change SameReduction (q.shift (1⁻¹) x.string) _
    rw [inv_one,shift_one]
    exact h.seed

lemma Planted.offset {x : q.Site s} {P} {g} (h : Planted x P g) (j) :
    Planted (x.offset j) P (g*j) := by
  refine ⟨?_,h.seed⟩
  simp [Site.offset,Loupe.addr,h.label,mul_smul]

end


lemma Drifts.Step.either {r} (s : Drifts.Step S r)
    {x} (hx : x ∈ S.chart.cube r) :
    x ∈ S.chart.cube ((1 + 0.1) * r) ∧ x⁻¹ ∈ S.chart.cube ((1 + 0.1) * r) := by
  refine ⟨S.chart.cube_mono (by linarith [s.pos]) hx, ?_⟩
  rw [← one_mul r] at hx
  exact s.inv (by norm_num) hx

lemma Drifts.Step.three {r} (s : Drifts.Step S r)
    {x} (hx : x ∈ S.chart.cube ((1 + 0.1) * r))
    {y} (hy : y ∈ S.chart.cube ((1 + 0.1) * r))
    {z} (hz : z ∈ S.chart.cube ((1 + 0.1) * r)) :
    x*y*z ∈ S.chart.cube (4*r) :=
  S.chart.cube_mono (by linarith [s.pos]) (s.mul (by norm_num) (by norm_num)
    (s.mul (by norm_num) (by norm_num) hx hy) hz)

namespace Antenna

variable [GenericKit.{0}] (a : Antenna S B b f t) {i : a.I}

structure Footing (D : Dress) (i : a.I) (K V : Set (Offset S.n F)) : Prop where
  step : Drifts.Step S (a.s.m D i).coldSide
  land (j) : j ∈ a.mask → (a.drift i)⁻¹ * j ∈ K
  tight (g) : g ∈ K → ∃ j ∈ a.mask, ∀ z ∈ S.chart.cube (a.s.m D i).coldSide,
    ∀ y ∈ S.chart.cube (a.s.m D i).coldSide, j⁻¹ * (a.drift i * g) * z * y⁻¹ ∈ V

variable {a} {K V : Set (Offset S.n F)} (seat : a.Footing D i K V)
  {c : a.Center i}
  {τ : Type} {P : τ → SeedPatch (a.s.q i) false} {marked : τ}
  (mark : Planted ((a.focus c).site false) (P marked) (a.drift i))
  (mask : a.mask = (P marked).mask)
  (distinct : SeedPatch.Distinct P V)

include seat mark mask distinct

lemma Footing.clash [HaveLocale] {g} (hg : g ∈ K)
    {k x h} (hh : h ∈ (P k).mask) (hx : Planted x (P k) h)
    {y} (hy : y ∈ S.chart.cube (a.s.m D i).coldSide)
    (meet : ¬ FrostApart (a.s.m D i) (a.lit c g) (x.offset y)) :
    marked = k ∧ g⁻¹ * ((a.drift i)⁻¹ * h) * y ∈ S.chart.cube (a.s.m D i).coldSide := by
  obtain ⟨j,hj,tight⟩ := seat.tight g hg
  rw [mask] at hj
  have small : ∀ z ∈ S.chart.cube (a.s.m D i).coldSide,
      ((a.drift i * g)⁻¹ * j)⁻¹ * z * ((h*y)⁻¹ * h) ∈ V := by
    intro z hz
    simpa [mul_assoc] using tight z hz y hy
  obtain ⟨e,v⟩ := distinct.of_not_frostApart hj hh ((mark.offset g).match j)
    ((hx.offset y).match h) small meet
  exact ⟨e,by simpa [mul_assoc] using v⟩

lemma Footing.apart [HaveLocale] (s : Skater S f D (a.s.m D i))
    {k x h} (hh : h ∈ (P k).mask) (hx : Planted x (P k) h)
    {y} (hy : y ∈ S.chart.cube (a.s.m D i).coldSide)
    (aligned : marked = k →
      ∃ p ∈ s.diag, p⁻¹ * ((a.drift i)⁻¹ * h) ∈ S.chart.cube (a.s.m D i).coldSide) :
    ∀ g ∈ K, s.Far g → FrostApart (a.s.m D i) (a.lit c g) (x.offset y) := by
  intro g hg far
  by_contra meet
  obtain ⟨eq,u⟩ := seat.clash mark mask distinct hg hh hx hy meet
  obtain ⟨p,hp,v⟩ := aligned eq
  have knot := seat.step.three (seat.step.either u).1 (seat.step.either hy).2
    (seat.step.either v).2
  rw [mul_inv_cancel_right, mul_inv_rev p⁻¹, inv_inv, ← mul_assoc, mul_inv_cancel_right] at knot
  exact far p hp (S.chart.cube_mono (by linarith [seat.step.pos]) knot)

omit seat mark mask distinct

lemma footing [HaveTrajectory] (a : Antenna S B b f t) (h : a.s.Wears D)
    (hv : V ∈ 𝓝 (1 : Offset S.n F)) :
    ∃ U ∈ 𝓝 (1 : Offset S.n F), ∀ {K}, a.Shelter K → a.Tight K U →
      ∀ᶠ i in a.s.U.f, a.Footing D i K V := by
  let f (p : Offset S.n F × Offset S.n F × Offset S.n F) :=
    p.1 * p.2.1 * p.2.2⁻¹
  have lim : Tendsto f (𝓝 (1,1,1)) (𝓝 1) := by
    simpa [f] using (show Continuous f by unfold f; fun_prop).tendsto (1,1,1)
  obtain ⟨U,u,W,w,sub⟩ := mem_nhds_prod_iff.mp (lim hv)
  obtain ⟨B,b,C,c,prod⟩ := mem_nhds_prod_iff.mp w
  refine ⟨U,u,fun {K} shelter tight => ?_⟩
  have near := S.okLie.chart_ok.near_cube (eventually_mem_set.mpr (inter_mem b c))
  obtain ⟨W',w',room⟩ := shelter.roomy
  have inv : Tendsto (fun i => (a.drift i)⁻¹) a.s.U.f (𝓝 1) := by simpa using a.still.inv
  filter_upwards [tight,inv w',(a.late h).eventually
    (Drifts.step_cold S S.okLie.chart_ok.toLocal),
    (a.late h).eventually ((Micro.coldSide_lim.mono_right nhdsWithin_le_nhds).eventually near)]
    with i tight drift step near
  refine ⟨step,fun j hj => ?_,fun g hg => ?_⟩
  · simpa using room (Set.mul_mem_mul (Set.mul_mem_mul drift hj) (mem_of_mem_nhds w'))
  · obtain ⟨j,hj,hit⟩ := tight g hg
    exact ⟨j,hj,fun z hz y hy => @sub (j⁻¹ * (a.drift i * g),z,y)
      ⟨hit, prod ⟨(near _ hz).1,(near _ hy).2⟩⟩⟩

omit [GenericKit] in
private lemma side_le_cold (m : Micro) (x : Chip) (can : x.radius = none) :
    x.side m ≤ m.coldSide := by
  rw [x.side_canonical m can]
  exact Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow_of_exponent_le m.lg_gt.le
    (by linarith [x.expo_max])))

lemma offset_cold (a : Antenna S B b f t) (h : a.s.Wears D)
    (client : Client b D) {i : a.I} {x n} (hx : a.s.r.Allows D.hull n i x) :
    x.offset client.badge ∈ S.chart.cube (a.s.m D i).coldSide := by
  have badge : client.badge ∈ D.hull := Finset.mem_union_right _ client.pin.property
  have inCube := hx.inside _ badge
  have price : a.s.r.x client.badge = client.badge.chip := h.price _ client.pin.property
  rw [price] at inCube
  refine S.chart.cube_mono ?_ inCube
  rw [show a.s.r.micro i client.badge = a.s.m D i from h.uniform i _ client.pin.property]
  exact side_le_cold _ _ rfl

end Antenna
end OAI.NumberTheory.Langlands.LatticeModifications.Point
