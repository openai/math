module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tramline.Ray
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Seeing
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Track

import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone
import OAI.NumberTheory.Langlands.BenchFare

/-!
# Prices on narrow rays

On a focused bare slot (Illum). Prices at pencil positions; fee
payment along a `Track`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tramline

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

open DG Emission Supply Lab Pair Pair.Illum Probe

variable {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight} {U : UFrame I}
variable {F : Face} {m : f.records I} {O : Objective (f.years I) U F m}

/-- A focused Illum objective has price flexibility through any beam,
and also offers beams of dimension `d`. -/
structure Window (g : Focus O) (d : ℕ) : Prop where
  perspective : Perspective g
  bench : O.venue.P.Bench d
  routes : Routes O d
  display [CanvasLaw] {k} (t : Beamlet O k) {z : ℂ} {p} :
    0 < z.im → t.s.route (pt z) ∈ O.L.ctube → O.venue.P.Redeems (t.s.route (pt z)) p →
      (O.venue.P.price p).Display (Probe.price _ g.price (pt z)) (g.screen t.pencil)

omit [Db.Law] in
private lemma safe {d k : ℕ} {x v} {a b}
    (r : Track O k x a v b) (u : Routes O d) {s : O.Scope} (h : s.Open)
    (hx : s.Allows x a) (hv : O.head.live v b) : r.Safe s := by
  intro q hq
  rw [r.width, r.yaw]
  rcases hq.eq_or_lt with hq | hq
  · simpa only [← hq, zero_smul, add_zero] using hx
  · have h' := u.scale hv q hq
    exact ⟨u.head.live_add hx.live h', h.add hx h'⟩

omit [Serre.Available] [Db.Law] in
private lemma closed (s : Stencil Unit F) {z : ℂ} (hz : 0 < z.im)
    (v : 0 ≤ s.dir ()) :
    s.route (pt z) ∈ (orthant F).ctube := by
  have y : im (pt z) = z.im • Euler.axis () := by
    funext ⟨⟩; simp [Euler.axis_eq_single]
  rw [mem_ctube, s.im_route, y, map_smul, rx_axis, Stencil.mat_axis, orthant_nn]
  intro i
  have : 0 ≤ qr (s.dir ()) i := by simpa using v i
  exact mul_nonneg hz.le this

/-- Can use interior price coordinate p for this beam-coordinate. -/
structure Receipt (g : Focus O) {k} (t : Beamlet O k) (z : ℂ) (p : O.ι → ℂ) : Prop where
  closed : t.s.route (pt z) ∈ O.L.ctube
  redeem : O.venue.P.Redeems (t.s.route (pt z)) p
  charge (X) : (O.venue.P.price p).Z X =
    MvPolynomial.eval (-(t.s.route (pt z))) (O.venue.P.χ X)
  display [CanvasLaw] :
    (O.venue.P.price p).Display (Probe.price _ g.price (pt z)) (g.screen t.pencil)

lemma Window.receipt {g : Focus O} {d} (h : Window g d)
    {k} (t : Beamlet O k) {z : ℂ} {p} (hz : 0 < z.im) (c : t.s.route (pt z) ∈ O.L.ctube)
    (r : O.venue.P.Redeems (t.s.route (pt z)) p) : Receipt g t z p := by
  refine ⟨c, r, fun X => ?_, h.display t hz c r⟩
  rw [← h.bench.fare_Z c, r.fare, h.bench.fare_eq r.mem]
  rfl

variable {c : Seal.Mode}

local notation "B" => Objective.bare (f.years I) U F m c

/-- At an allowed left label, a track in this direction; any such track
(even of different dimension) has price receipts and eligibility of
widths from that label on. -/
theorem Window.tickets {g : Focus B} {d} (h : Window g d)
    {r : Ray F} (v : r.Valid (B).venue.P)
    {s : (B).Scope} (o : s.Open) {A q : ℚ} (hA : 0 < A)
    (left : s.Allows (F.extend (r.width A q)) 0) :
    Nonempty (Track B d (F.extend (r.width A q)) 0 (A • F.extend r.v) 0) ∧
    ∀ {k} (t : Track B k (F.extend (r.width A q)) 0 (A • F.extend r.v) 0),
      t.Safe s ∧ (∀ i, t.w i = F.extend (r.width A (q+i))) ∧
      ∀ z : ℂ, 0 < z.im → Receipt g t.toBeamlet z (r.price A q z) := by
  have lv : (B).head.live (F.extend r.v) 0 := v.white
  have live : (B).head.live (A • F.extend r.v) 0 := by
    simpa only [smul_zero] using h.routes.scale lv _ hA
  refine ⟨h.routes.tracks (F.supports_extend _) live,
    fun {k} t => ⟨safe t h.routes o left live, fun i => ?_, fun z hz => ?_⟩⟩
  · rw [t.width, r.width_add, map_add, map_smul, map_smul]
  have x : t.s.origin = r.width A q := t.origin.trans (F.pack_extend _)
  have dir : t.s.dir () = A • r.v := by
    refine t.dir.trans ?_
    change F.pack (A • F.extend r.v) = A • r.v
    rw [map_smul, F.pack_extend]
  refine h.receipt t.toBeamlet hz ?_ (v.redeems h.bench hA x dir hz)
  refine closed t.s hz ?_
  rw [dir]
  intro i
  have vi : 0 ≤ r.v i := (F.extend_val r.v i) ▸ v.white.nonneg i
  exact mul_nonneg hA.le vi

omit [Serre.Available] [Db.Law] in
theorem Ray.compact_tube (r : Ray F) (w : (orthant F).Pos r.w)
    (q : ℚ) {z : ℂ} (hz : 0 < z.im) :
    ∃ K, IsCompact K ∧ K ⊆ (orthant F).tube ∧
      ∀ A ≥ (1 : ℚ), ∃ x ∈ K, (A : ℝ) • x = r.price A q z := by
  obtain ⟨K, hk, h⟩ := r.compact q z
  refine ⟨K ∩ {x | im x = z.im • r.w}, hk.inter_right ?_, ?_, fun A ha ↦ ?_⟩
  · exact isClosed_eq (by fun_prop) continuous_const
  · rintro x ⟨-, hx : im _ = _⟩
    change (orthant F).Pos (im x)
    rw [hx]
    exact (orthant F).smul hz w
  obtain ⟨x, hx, eq⟩ := h A ha
  refine ⟨x, ⟨hx, ?_⟩, eq⟩
  have u : (A : ℝ) ≠ 0 := by positivity
  change im x = z.im • r.w
  apply smul_right_injective _ u
  dsimp only
  rw [← map_smul, eq, Ray.price]
  simp only [map_add, map_neg, map_smul, im_rc, im_ic, smul_zero, neg_zero, zero_add]
  exact smul_comm _ _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Tramline
