module
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis.Itinerary
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis.Skis
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.WelcomeAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone
import OAI.NumberTheory.Langlands.Price.CompareBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Warm.Display
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Arctic geometry: both plates

At each high scale,

* West: one X test from assay to payable layers.
* East: Y test panel priced with ticket. Widths run on the chosen
  interior ray both for the Gate comparison and the course.
* Day: synchronize a Y paid panel, realizing its wires by a coupon.
  Uniformly for a common selection (`pose₀`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis

open DG Emission Supply PIT Pair Pair.Illum Filter Rink WinterClub
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

section

variable {d : ℕ} (p : Pair.Plate d 1)

/-- One cube with its low vertex at the leftmost column of the panel. -/
def west : p.panel.Test where
  x := ⟨fun _ => -1, fun _ => by
    change -(1 : ℕ) ≤ (-1 : ℤ) ∧ -1 ≤ (p.top : ℤ)
    omega⟩
  i := ()
  fits := by
    change (-1 : ℤ) + d + 1 ≤ (p.top : ℤ)
    have := p.fits
    omega

def level (j : p.Point) : ℚ := 1 + (j.val () : ℚ)

lemma level_nonneg (j : p.Point) : 0 ≤ level p j := by
  have hj : -1 ≤ j.val () := by exact (j.property ()).1
  unfold level
  exact neg_le_iff_add_nonneg'.mp (by exact_mod_cast hj)

lemma level_west (l : ℕ) (i : (west p).Layer l) :
    level p ((west p).pt i) = l := by
  unfold level Panel.Test.pt
  rw [Panel.Test.point_val, Pi.add_apply, i.property]
  change 1 + ((-1 + Probe.axis () (l : ℤ) () : ℤ) : ℚ) = _
  simp

lemma stretch (j : p.Point) (w v : Qty) :
    w + v + p.grade j • (p.step⁻¹ • v) = w + level p j • v := by
  rw [p.grade_eq, add_assoc, smul_smul, mul_right_comm, mul_inv_cancel₀ p.pos.ne',
    one_mul, level, add_smul, one_smul]

end

open Lab

section

theorem route_one {ι : Type} (s : Stencil Unit ι) (z : ℂ) :
    s.route (Probe.pt z) = z • rc (qr (s.dir ())) - rc (qr s.origin) := by
  have eq : Probe.pt z = z • rc (qr (Euler.axis ())) := by
    classical
    funext i; cases i; simp [Probe.pt, Euler.axis_eq_single]
  rw [eq, Stencil.route_apply, map_smul, cx_rc, rx_qr, Stencil.mat_axis]

end

variable {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight} {U : UFrame I}
variable {e : Spool f U} {F : Face} {m : f.records I} {c : Seal.Mode}
variable {t : XP.Narrow (f.years I)} {a : ℚ} {wide : Qty → Prop} {pose : Qty → ℚ → Prop}
variable {H : Face} {wide' : Qty → Prop} {M : Type} [GeneralizedBooleanAlgebra M]
variable (x : Bare e F m c wide) (u : Paid e F m c t a pose) (y : Bare e H m c wide')
variable (d : Deal y.hall x.hall M) (g : Game u.hall y.hall M (Option F))
variable {W : Type} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
variable (q : Geography W) (area : M → ℝ) (s : ℕ → ℕ)

section West

abbrev Bare.width (i : x.Eye) := i.w

open Warm

theorem Bare.path [CanvasLaw]
    {w v : Qty} (hw : x.allows w) (hv : F.White v)
    (day : Daytime f U F m c s)
    {p : Pair.Plate (F.light s) 1} {h} (ready : p.Ready h) :
    ∃ mx : Mosaic x.hall p.panel, Ski mx (west p) ∧ ∀ l (i : (west p).Layer l),
      x.width (mx.tile ((west p).pt i)) = w + (l : ℚ) • v := by
  have wh := white_smul hv (inv_pos.mpr p.pos)
  obtain ⟨r⟩ : Nonempty (Track x.O (F.light s) (w+v) 0 (p.step⁻¹ • v) 0) :=
    day.routes.tracks (x.white (x.add hw hv)).supports wh
  have width (j : p.Point) : r.w (p.grade j) = w + level p j • v :=
    (r.width _).trans (stretch p j w v)
  have safe : r.SafeOn x.scope p := by
    intro j
    rw [width,r.yaw,smul_zero,add_zero]
    rcases (level_nonneg p j).eq_or_lt with h|h
    · rw [← h, zero_smul, add_zero]
      exact hw
    exact x.add hw (white_smul hv h)
  exact ⟨_, ski (day.movie x.finder).toPerspective x.mount x.lens x.isOpen
    ready r.toBeamlet safe (west p),
    fun l i => (width _).trans (by rw [level_west])⟩

namespace Itinerary

variable {x u y d g q area s}
variable (k : Itinerary x u y d g q area s)

theorem high_pay {n fee : ℚ} (hn : 0 < n)
    (ok : u.allows (k.w + n • k.uX) fee) (l : ℕ) :
    u.allows (k.w + ((l+1 : ℕ) : ℚ) • (n • k.uX)) fee := by
  induction l with
  | zero => simpa using ok
  | succ l ih =>
    have r := XP.live_zero k.watch.aperture (white_smul k.windyX.white hn)
    rw [Nat.cast_add,Nat.cast_one,add_smul,one_smul,← add_assoc]
    simpa only [add_zero] using u.add ih r

theorem treks [CanvasLaw] (η : ℝ) (shift : ℚ) :
    ∀ᶠ n : ℚ in atTop, ∃ mx : Mosaic x.hall k.px.panel,
      Trek k.course (k.collar η shift) (span x q) (position x) (ramp x u)
        n mx (west k.px) ∧
      x.width (mx.tile ((west k.px).pt (base (west k.px)))) = k.w := by
  have wt := (x.white k.ws).supports
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (-shift),
    u.advance k.windyX wt (k.watch.yaw k.ws) shift] with n hn nz ok
  obtain ⟨mx,ski,width⟩ := x.path s k.ws (white_smul k.windyX.white hn)
    k.watch.dayX k.xready
  have base_eq : x.width (mx.tile ((west k.px).pt (base (west k.px)))) = k.w := by
    rw [width,Nat.cast_zero,zero_smul,add_zero]
  refine ⟨mx, ⟨ski, ⟨rfl, fun _ _ => rfl⟩, congrArg q.reach base_eq, ?_, ?_, ?_⟩, base_eq⟩
  · intro l i
    change q.reach (x.width _) = q.reach k.w + (n : ℝ) • q.reach (k.rise l)
    rw [width,k.watch.reach_add,smul_comm _ n, k.watch.reach_smul]
    simp [rise]
  · intro l i
    have ok' := k.high_pay hn (ok (n+shift) (by linarith) le_rfl) l
    rw [← width (l+1) i] at ok'
    change ∃ _ _, ramp _ _ _ ((n : ℝ) + shift) _ _
    rw [← Rat.cast_add]
    exact x.offer u _ _ ok'
  · intro l i j
    change needle _ (x.width _) _ = needle _ (x.width _) _
    rw [width,width]

end Itinerary

end West

section East

theorem Bare.price {d : ℕ} {v : Qty} (r : Track x.O d v 0 v 0) (h : ℚ) :
    r.price h = pole F v h := by
  unfold Beamlet.price
  rw [route_one, r.dir, r.origin]
  funext i
  change ↥F at i
  simp only [Pi.sub_apply, Pi.smul_apply, rc_apply, qr_apply, smul_eq_mul]
  change Plate.z h * ((v i : ℝ) : ℂ) - ((v i : ℝ) : ℂ) = _
  simp [pole, sub_mul]

namespace Itinerary

variable {x u y d g q area s}
variable (k : Itinerary x u y d g q area s)

/-- Y mosaic with rigid width law and price ticket. -/
structure East (n : ℚ) (m : Mosaic y.hall k.py.panel) : Prop where
  width (j) : y.width (m.tile j) = k.rate j • n • k.v
  ticket : ∃ P, Ticket g.batch (m.booth k.py.budget P) (k.T / (n : ℝ)^g.m)

theorem East.pass {k : Itinerary x u y d g q area s} {n : ℚ} {m}
    (h : k.East n m) : Pass g k.course (span y q) n m where
  ticket := h.ticket
  width j := by
    change q.reach (y.width _) = (n : ℝ) • q.reach _
    rw [h.width, smul_comm _ n, k.watch.reach_smul]

abbrev Beam (n : ℚ) := Track y.O (H.light s) (n • k.v) 0 (n • k.v) 0

theorem white {n : ℚ} (hn : 0 < n) : H.White (n • k.v) :=
  white_smul k.windyY.white hn

theorem shiftPrice {n : ℚ} (r : k.Beam n) :
    r.price k.hy = (n : ℝ) • pole H k.v k.hy := by
  rw [y.price]
  ext i : 1
  simp [pole]
  ring

theorem east [WelcomeAPI] {n : ℚ} (hn : 1 ≤ n) (r : k.Beam n)
    (safe : r.SafeOn y.scope k.py) :
    k.East n (y.setup.mosaic (r.band y.lens safe)) where
  width j :=
    (r.width (k.py.grade j)).trans (by rw [rate,add_smul,one_smul])
  ticket := by
    have hn0 := one_pos.trans_le hn
    have hz : r.price k.hy ∈ y.O.L.tube := by
      rw [y.price]
      exact pole_in y (fun i hi => mul_pos hn0 (k.windyY.strict _ hi)) k.ypos
    have fits := (k.watch.dayY.movie y.finder).fits r.toBeamlet y.lens safe
      ⟨k.hy,k.ypos,k.yready,hz,(Price.Close.refl _).mono (by norm_num)⟩
    have : LengthComplete (f.E U) := k.watch.game.choose_spec.left.complete
    refine ⟨_, y.setup.good fits,
      WelcomeAPI.welcomes fits.projects (k.watch.direct _ hz),
      div_nonneg k.nonneg (pow_nonneg (by exact_mod_cast hn0.le) _), ?_⟩
    intro Z
    change |g.ψ Z| ≤ _ * (y.O.venue.P.price (r.price k.hy)).mass Z
    rw [k.shiftPrice]
    exact k.bounds _ (by exact_mod_cast hn) Z

theorem safe {n : ℚ} (hn : 0 < n) (r : k.Beam n) (g : y.allows (n • k.v)) :
    r.SafeOn y.scope k.py :=
  (r.safe k.watch.dayY.routes y.isOpen g (k.white hn)).on _

theorem mosaics [WelcomeAPI] : ∀ᶠ n : ℚ in atTop, ∃ m, k.East n m := by
  filter_upwards [eventually_ge_atTop 1, y.ray k.windyY] with n hn hy
  have hw := k.white (one_pos.trans_le hn)
  obtain ⟨r⟩ : Nonempty (k.Beam n) := k.watch.dayY.routes.tracks hw.supports hw
  exact ⟨_, k.east hn r (k.safe (one_pos.trans_le hn) r hy)⟩

omit [Serre.Available] [Db.Law] in
theorem scale_limit : Tendsto (fun n : ℚ => (n : ℝ)) atTop atTop := by
  refine tendsto_atTop.mpr fun r => ?_
  obtain ⟨q,h⟩ := exists_rat_gt r
  filter_upwards [eventually_ge_atTop q] with n hn
  exact h.le.trans (by exact_mod_cast hn)

theorem alpine [WelcomeAPI] :
    Alpine g k.course (span y q) (position x) (ramp x u) where
  rays := k.watch.rays
  passes := scale_limit.frequently (k.mosaics.frequently.mono (by
    rintro n ⟨m,h⟩; exact ⟨m,h.pass⟩))

theorem snowfall (Ω : M) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℚ in atTop, ∀ i : x.Eye, i.w = k.w →
      ∀ m, k.East n m →
        Snow k.course d Ω area i m (ε * (n : ℝ)^(g.m+g.m)) := by
  let c (j : k.J) := k.rate (Party.face j)
  filter_upwards [k.fires c (fun j => k.rate_pos _) Ω ε hε] with n hn
  intro i hi m h
  refine hn _ i (fun j => ?_) hi
  exact (h.width _).trans (by rw [smul_comm _ n,mul_smul])

end Itinerary

end East

namespace Itinerary
variable {x u y d g q area s}
variable (k : Itinerary x u y d g q area s)
variable (pose₀ : Qty → ℚ → Prop) {t₀ : XP.Narrow (f.years I)}

/-- Once the selection rule is held fixed, eligibility on our Y ray at every
large scale, uniformly over all paid chambers. -/
theorem ray :
    ∀ᶠ n : ℚ in atTop, ∀ t (u : Paid e H m c t a pose₀), u.allows (n • k.v) n := by
  by_cases hex : ∃ t, Nonempty (Paid e H m c t a pose₀)
  · obtain ⟨_,⟨u⟩⟩ := hex
    filter_upwards [u.ray k.windyY] with n h
    exact fun _ _ => ⟨h.live,h.sel⟩
  · exact Eventually.of_forall fun _ _ u => (hex ⟨_,⟨u⟩⟩).elim

variable {pose₀}

structure Partner (core : Paid e H m c t₀ a pose₀)
    (n : ℚ) (my : Mosaic y.hall k.py.panel) where
  up : Mosaic core.hall k.py.panel
  σ (j) : Slip y core (my.tile j) (up.tile j)
  fee (j) : core.rate (up.tile j) = n
  ski (s : k.py.panel.Test) : Warm.Ski up s
  edge (s : k.py.panel.Test) (l z j) :
    (σ (s.pt j)).incl ≫ₐ my.printArrow s l z j =
      up.printArrow s l z j ≫ₐ (σ (s.pt z)).incl

variable (pose₀)

theorem partners [CanvasLaw] [WelcomeAPI] :
    ∀ᶠ n : ℚ in atTop, ∀ t (core : Paid e H m c t a pose₀),
      Nighttime f U H m c t a s → ∃ my, k.East n my ∧ Nonempty (k.Partner core n my) := by
  filter_upwards [eventually_ge_atTop 1, y.ray k.windyY, k.ray pose₀]
    with n hn hy ok
  intro t core night
  have hu := ok t core
  have hn0 := one_pos.trans_le hn
  have hv := k.white hn0
  obtain ⟨pair⟩ := night.duet hv.supports hv n
  let r := pair.toTandem
  have h := k.safe hn0 r.bare hy
  have h' : r.paid.SafeOn core.scope k.py :=
    (r.paid.safe night.routes core.isOpen hu (XP.live_zero k.watch.aperture hv)).on _
  have vu := (night.movie core.finder).toPerspective
  have vy := (k.watch.dayY.movie y.finder).toPerspective
  refine ⟨_, k.east hn r.bare h, ⟨{
    up := core.setup.mosaic (r.paid.band core.lens h')
    σ := fun j => ⟨rfl,(r.paid.width _).trans (r.bare.width _).symm⟩
    fee := fun _ => r.fee _
    ski := ski vu core.mount core.lens core.isOpen k.yready r.paid.toBeamlet h'
    edge := fun s l z j =>
      (r.square y.finder core.finder core.lens h h' vu vy s l z j).symm
  }⟩⟩

theorem core_lift :
    ∀ᶠ n : ℚ in atTop, ∀ t (core : Paid e H m c t a pose₀) my, k.East n my →
      ∀ j, ∃ i, Slip y core (my.tile j) i ∧ core.rate i = n := by
  filter_upwards [eventually_gt_atTop 0, k.ray pose₀] with n hn ok
  intro t core my hm j
  have hu := ok t core
  apply y.lift core
  change core.allows (y.width _) n
  rw [hm.width]
  rcases (k.py.grade_nonneg j).eq_or_lt with hj|hj
  · simpa [rate, ← hj] using hu
  · simpa [rate, add_smul] using core.add hu
      (XP.live_zero k.watch.aperture (white_smul (k.white hn) hj))

open Warm

theorem days [CanvasLaw] [WelcomeAPI]
    (Ω : M) (η : ℝ) (shift : ℚ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℚ in atTop, ∀ value t (core : Paid e H m c t a pose₀) plus,
      Sample x u y d g q area s Ω η value core plus shift n →
      Day g k.course (k.collar η shift) d (span x q) (span y q) (position x)
        (ramp x u) (ramp y core) Ω area value n ε := by
  have := k.watch.lengths
  have good := k.watch.game.choose_spec.left.batch
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (-shift), k.treks η shift,
    k.partners pose₀, k.snowfall Ω ε hε] with n hn hn' route partner snow
  intro value t core plus samp
  obtain ⟨Z,φ,full,hvalue⟩ := samp.coupon
  obtain ⟨mx,trek,base⟩ := route
  obtain ⟨my,east,⟨P⟩⟩ := partner _ core samp.night
  let cuts : Party.BoothCuts y.hall k.py.panel :=
    ⟨my, fun j => (P.σ j).incl.range, fun j => (P.σ j).incl.range⟩
  have shiftpos : 0 < (n : ℝ) + shift := by
    exact_mod_cast (show (0 : ℚ) < n + shift by linarith)
  refine ⟨by exact_mod_cast hn, shiftpos, _, _, _, mx, west k.px, cuts, trek,
    east.pass, ?_, ?_, snow _ base my east⟩
  · obtain ⟨_,ticket⟩ := east.ticket
    refine ⟨
      Display.show_all cuts.cut ticket.good ticket.welcomes good
        (f := φ) (fun j => full (P.σ j) (P.fee j)),
      (fun _ => le_rfl),
      Display.earns cuts.core ticket k.watch.charge good
        (f := φ) (fun j => full (P.σ j) (P.fee j)) hvalue, ?_⟩
    intro j
    let i := Party.face j
    refine ((len _).rk_monic (P.σ i).mono).trans ((samp.whole _).trans ?_)
    rw [(P.σ i).width, P.fee]
    have eq : q.reach ((my.tile i : y.Eye).w) = (n : ℝ) • k.course.v j :=
      east.pass.width j
    rw [eq]
    rfl
  · refine ⟨P.up, fun j => (P.σ j).incl, P.ski,
      fun j => ⟨P.σ j, congrArg (fun n : ℚ => (n : ℝ)) (P.fee j), rfl⟩,
      fun _ => rfl, P.edge⟩

end Itinerary

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis
