module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Civic.API
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.East
public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Civic.Patch
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Service
import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Civic.Slope
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabOps
import OAI.NumberTheory.Langlands.Price.CompareBasic

/-! # The width theorem (proof)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency.Civic

open DG Emission Supply PIT Stereo Pair Illum Exchange Borealis Permafrost
open scoped Ac

set_option autoImplicit false

/-! ## Prices for strides on tracks

Price formula in direction coordinates; independent of track choice.
-/

section

open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab

section
variable {ι : Type}

abbrev point (h : ℚ) (v x : ι → ℚ) :=
  Hub.ray h (qr v) + rc (-qr x)

lemma point_tube {L : Lab ι} {h : ℚ} (pos : 0 < h)
    {v} (p : L.Pos (qr v)) (x) : point h v x ∈ L.tube := by
  change L.Pos (im _)
  rw [map_add, im_rc, add_zero, Hub.im_ray]
  exact L.smul (by exact_mod_cast pos) p

end

variable {I : Type} {U : UFrame I} {f : Starlight}
  [Serre.Available.{0}]
  {F : Face} {r : f.records I} {e : Spool f U}

lemma track_price {O : Objective (f.years I) U F r} {d : ℕ} {x v} {y b}
    (t : Track O d x y v b) (h : ℚ) :
    t.price h = point h (O.head.label v b) (O.head.label x y) := by
  rw [Beamlet.price, radial_price, t.origin, t.dir]

omit [Serre.Available] in
/-- Bare direction qualifies. -/
lemma bare_pos {v} (p : Interior F v) :
    F.cone.Pos (qr (fun i : F => v i)) :=
  fun i => (Rat.cast_pos.mpr (p.pos _ i.property))

end

/-! ## Ordinary width theorem

We can ensure coverage of any finite collection, going around once more:
add an ordinary card through each slot. We control the direction and
step mesh. By using a sufficiently large step, we can absorb the
various price shifts and use the same price.
-/

section

open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Filter

variable {I : Type} {U : UFrame I} {f : Starlight}
  [Serre.Available.{0}] [Db.Law]
  {F : Face} {r : f.records I} {e : Spool f U}
variable {mode : Seal.Mode} {wide : Qty → Prop} (x : Bare e F r mode wide)
  (s : Desk x.hall)

variable {d : ℕ} (route : Routes x.O d)
  {v : Qty} (p : Interior F v)

section
variable {m : Mesh} (q : Stride m d)
include route p

lemma street : Nonempty (Street x s v q) :=
  ⟨⟨fun i => (route.tracks (route.head.bright (s.idx i).ok.live).1.supports
    (p.smul q.pos).white).some⟩⟩

lemma safe (k : Street x s v q) : k.Safe := by
  intro i
  refine ((k.track i).safe route x.isOpen ?_ (p.smul q.pos).white).on _
  exact ⟨(s.idx i).ok.live, (s.idx i).ok.sel⟩

lemma ready (ps : Perspective x.focus) (P : Price x.O.C)
    (all : ∀ (k : Street x s v q) i, (k.track i).Eligible q.plate P) :
    Ready x s v q where
  exists_reply := street x s route p q
  safe := safe x s route p q
  covered k := by
    have ok := safe x s route p q k
    have works (i) : ((k.cabinet ok).card i).Valid q.plate.budget P :=
      valid _ _ _ ps _ _ (all k i)
    have near (i) : Nonempty (AI (x.hall.view (s.idx i)) (x.hall.view
        (((k.cabinet ok).card i).m.tile q.plate.zero))) :=
      peer _ _ _ (k.track i) (ok i) ps _ rfl (show (_ : Idle) = 0 from Subsingleton.elim _ _)
    refine ⟨P, ?_⟩
    rintro (⟨(i | i), z⟩ | j)
    · exact ⟨.inr _, _, works _, _, near (.inl ⟨i, z⟩)⟩
    · exact ⟨.inr i, _, works i, z, ⟨.refl _⟩⟩
    · exact ⟨.inr _, _, works _, _, near (.inr j)⟩

end

include route p in
theorem around [GridAPI] [Price.InitialAPI] (ps : Perspective x.focus) {deg : ℕ}
    (bench : x.O.venue.P.Bench deg) (m : Mesh) :
    ∃ q : Stride m d, Ready x s v q := by
  obtain ⟨q, ok, _⟩ := Stride.tiny m d (by exact one_pos)
  let h := Pair.Plate.height d
  have pos : 0 < h := Pair.Plate.height_pos d
  let a := x.O.head.label (q.b • v) 0
  have p₀ : x.O.L.Pos (qr a) := bare_pos (p.smul q.pos)
  let reach (n) (hn) := q.scale n hn
  have close (i : s.Slot) : ∀ᶠ n in atTop, ∀ hn (k : Street x s v (reach n hn)),
      (k.track i).Eligible q.plate (x.O.venue.P.price (east h a n)) := by
    filter_upwards [east_close bench (Rat.cast_pos.mpr pos) p₀
      (-qr (x.O.head.label (s.idx i).w 0)) (by norm_num : (0:ℝ)<1/1000)] with n clos hn k
    refine ⟨h, pos, ok, ?_⟩
    have twist : x.O.head.label ((reach n hn).b • v) 0 = n • a := by
      funext j
      change F at j
      change ((n:ℚ) * q.b) * v j = n • (q.b * v j)
      rw [mul_assoc, nsmul_eq_mul]
    rw [track_price, twist]
    exact clos.2
  obtain ⟨n, pn, c⟩ := ((eventually_gt_atTop 0).and (eventually_all.mpr close)).exists
  exact ⟨reach n pn, ready _ _ route p _ ps _ fun k i => c i pn k⟩

end

/-! ## Nearby prices for XP

For a fixed stride, all launches starting with near enough labels
give tracks eligible at one common price.
-/

open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Filter _root_.Topology

lemma point_close {ι : Type} {L : Lab ι} {h : ℚ} (pos : 0 < h) {v}
    (p : L.Pos (qr v)) {C} {P : L.Chart C} {d} (b : P.Bench d) (x) :
    ∀ᶠ y in 𝓝 x, (P.price (point h v y)).Close (P.price (point h v x)) (1/1000) := by
  have t : Continuous (P.price ∘ point h v) :=
    b.cont.comp_continuous (by unfold point; fun_prop) (point_tube pos p)
  filter_upwards [Price.tendsto_iff.mp (t.tendsto x)
    (1/1000) (by norm_num)] with y hy
  exact hy.symm

set_option backward.isDefEq.respectTransparency.types false in
lemma Course.positive {F : Face} {p : Cuisine.Tide.Bay F} {a : ℚ}
    (c : Course p a) (ha : 0 < a) {b : ℚ} (bp : 0 < b) :
    (XP.wedge F a).cone.Pos (qr (xy F (b • c.v) b)) := by
  refine slope ha (fun i => Rat.cast_pos.mpr ((c.interior.smul bp).pos _ i.property))
    (Rat.cast_pos.mpr bp) ?_
  simp [xy, ← Finset.mul_sum]
  have g := c.steep
  rw [XP.cap, ← Finset.sum_attach] at g
  rw [mul_left_comm]
  exact_mod_cast (mul_one b).symm.trans_lt (mul_lt_mul_of_pos_left g bp)

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p₀ : Nat.Primes} {l : S.Scope p₀} {g : Rise l Unit}
  {I : Type} {U : UFrame I} {f : Starlight}
  [Serre.Available.{0}] [Db.Law]
  {T : Table g f U} {e : Spool f U} {π : T.Pulse}

theorem neighborhood (u : T.XP e π) (c : Course T.R T.a) (ha : 0 < T.a)
    {h : ℚ} (hp : 0 < h) {d : ℕ} (q : Stride c.m d) (ready : q.plate.Ready h)
    {deg} (bench : u.O.venue.P.Bench deg) :
    ∃ N ∈ 𝓝 (base c), ∃ P,
      ∀ l : Launch c d, l.label ∈ N →
        ∀ t : Track u.O d l.x l.y (q.b • c.v) q.b, t.Eligible q.plate P := by
  have p : u.O.L.Pos (qr (xy T.F (q.b • c.v) q.b)) :=
    c.positive ha q.pos
  refine ⟨_, point_close hp p bench (base c),
    u.O.venue.P.price (point h (xy T.F (q.b • c.v) q.b) (base c)), fun l mem t => ?_⟩
  refine ⟨h, hp, ready, ?_⟩
  rw [track_price]
  exact ⟨point_tube hp p _, mem⟩

/-! ## Successfully touring the paid pencils

First choose the stride for the paid cards. Then pick finitely many
starts, including the tiles of a glint (made small enough). Any reply
works: the cards are valid at a common price; we have the needed
coverage; first tiles alone are enough for anchors.
-/

section

variable {H : T.Sky} (h : H.Issued)
  (x : T.X e) {u : T.XP e H.x} {c : Course T.R T.a} {t : Tour c (T.F.light T.s)}

section
variable (r : Reply u t)

lemma fits (pos : 0 < t.high) (ok : t.star.plate.Ready t.high) :
    (r.glint h x).Fits := by
  refine h.coin_fits _ _ _ _ _ _ _ _ pos ok ?_
  rw [track_price]
  exact point_tube pos (bare_pos (c.interior.smul t.star.pos)) _

lemma anchors (en : Enough t.star t.list) :
    Anchors u (Pair.Batch.unit '' Set.range (r.desk h x).idx) := by
  intro p low zero
  apply en.interp p low
  intro i
  have vanish := zero _ ⟨_, ⟨.inl ⟨i, t.ride.plate.zero⟩, rfl⟩, rfl⟩
  change (∑ᶠ _ : Unit, MvPolynomial.eval (Lab.qr (u.O.label
    (Beamlet.tile (r.safe h i) t.ride.plate.zero).p)) p) = 0 at vanish
  rw [finsum_unique, label_zero] at vanish
  exact vanish

lemma covered (en : Enough t.star t.list)
    (P : Price u.O.C) (price : ∀ i, (r.track i).Eligible t.ride.plate P) :
    (r.desk h x).Covered := by
  have ps := (h.nightX.movie u.finder).toPerspective
  have valid' (i) : ((r.paid h).card i).Valid t.ride.plate.budget P :=
    valid _ _ _ ps _ _ (price i)
  refine ⟨P, ?_⟩
  rintro (⟨i, j⟩ | n)
  · exact ⟨i, _, valid' i, j, ⟨.refl _⟩⟩
  obtain ⟨l, w, fee⟩ := en.covers n
  refine ⟨l, _, valid' l, _, peer _ _ _ (r.track l) (r.safe h l) ps
    ((r.glint h x).tile' n) (Eq.trans ?_ w.symm)
    (((r.glint h x).fee n).trans fee.symm)⟩
  erw [Stride.atTile, mul_smul]
  exact r.duet.width _

end

theorem visit [GridAPI] (sample : Sampling)
    (u : T.XP e H.x) {deg} (bench : u.O.venue.P.Bench deg) (c : Course T.R T.a) :
    ∃ t : Tour c (T.F.light T.s), ∀ r : Reply u t, r.Good h x := by
  obtain ⟨q, ready, tiny⟩ := Stride.tiny c.m (T.F.light T.s) c.pos
  have pos := Pair.Plate.height_pos (T.F.light T.s)
  obtain ⟨N, nb, P, elig⟩ := neighborhood u c h.aperture pos q ready bench
  obtain ⟨star, short, ok, s, en, near⟩ := collect sample c (sound h) h.aperture (T.F.light T.s) nb
  refine ⟨⟨star, Pair.Plate.height (T.F.light T.s), q, short, tiny, s⟩, fun r =>
    ⟨covered h x r en P (fun i => elig _ (near i) _), fits h x r pos ok, anchors h x r en⟩⟩

end

theorem width_of_sampling [GridAPI] [Price.InitialAPI] [XP.Service]
    (sample : Sampling) {H : T.Sky} (h : H.Issued) : Width h where
  tour x u c := by
    obtain ⟨_, bench⟩ := (h.backedX.valid T.c T.c).license.bound
    exact visit h x sample u bench c
  streetX x s m _ p := by
    obtain ⟨_, bench⟩ := (h.backedX.valid T.c T.c).staffed.bound
    exact around x s h.dayX.routes p (h.dayX.movie x.finder).toPerspective bench m
  streetY y s m _ p := by
    obtain ⟨_, hq⟩ := h.someY
    obtain ⟨_, bench⟩ := ((h.backedY hq).valid T.c T.c).staffed.bound
    exact around y s h.dayY.routes p (h.dayY.movie y.finder).toPerspective bench m

end OAI.NumberTheory.Langlands.LatticeModifications.Currency.Civic
