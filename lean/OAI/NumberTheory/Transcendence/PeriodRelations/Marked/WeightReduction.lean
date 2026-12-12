module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.GenericReduction
public import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Affine
public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular
public import OAI.NumberTheory.Transcendence.Geo.Betti.PD
public import OAI.NumberTheory.Transcendence.Geo.Betti.KunB
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.PairSpec
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Mixed
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTate
public import OAI.NumberTheory.Transcendence.Geo.Kahler.HodgePolar
import OAI.NumberTheory.Transcendence.Geo.Gauge.FinBasis
import OAI.NumberTheory.Transcendence.Geo.Proj.Coprod
import OAI.NumberTheory.Transcendence.Groups.RSys.MixedClosure
import OAI.NumberTheory.Transcendence.Groups.RSys.Polarization
import OAI.NumberTheory.Transcendence.Geo.PD.Perfect
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchPure
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Pack
import OAI.NumberTheory.Transcendence.MumfordTate.Refine.ClosedPair
import OAI.NumberTheory.Transcendence.Groups.RSys.Tate

/-!
# Weight and source reduction at generic point

Working at a single embedding, on the universal systems for the gauges
(and Hodge action). We combine

* strong generic reach (`Harvest`);
* Poincaré duality;
* closed intersection cube of a normal crossings divisor;
* the method of `MumfordTate.Realization.WeightReduction` for reading weights by
  cell cuts, adapted here to these gauge systems and to control
  dimensions and twists;
* purity and polarization of smooth projective cohomology.

More precisely, let Y be any Nori system. Demand a single smooth affine top
presentation covering **Y, its dual, and the unit**. Untwisting the
harvest puts this presentation at

* degree d (= dimension),
* twist t = d−1−a with a large positive.

Dualize via the pairing with compactly supported cohomology, realized by
a proper cell (the closed cube). This simultaneously gives a proper cell
presentation for all three at

* degree d,
* twist d−t = 1+a > 0.

Even t must be nonnegative: proper presentation has weights at most
d−2(1+a), and carries the weight-zero unit.

Further, the cube has its degree-j terms pure dimensional of dimension d−j
(if negative, empty). Thus passing to a homogeneous layer and packing into
a single smooth projective variety preserves pure dimensionality.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Marked
open Cell MumfordTate Groups

namespace Sources

variable {k : Type} [Field k] {s : k →+* ℂ}
  {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  {i a w : ℤ} {X : Cell (SchFT k)}

local notation "τ" => GSys.tate s
local notation "η" => hodgeGauge s

abbrev twisted (a : ℤ) (b : X.BBasis s i n) :=
  (X.gsys s i b).tateTwist τ a

local notation "𝟙ᵣ" => RSys.unit ⊤ (Gauge s)

abbrev Proper (X : Cell (SchFT k)) :=
  ∀ j, Smooth (X.X j).π ∧ IsProjective (X.X j).π

structure GradedDimension (X : Cell (SchFT k)) (d : ℤ) : Prop where
  nonneg (j : X.ι) : 0 ≤ X.deg j
  dim (j : X.ι) (x : (X.X j).X) : ((X.X j).π.rdim x : ℤ) = d - X.deg j

section Weights

lemma pull {B : Cell (SchFT k)} (f : B ⟶ X)
    (r : X.BBasis s i n) (v : B.BBasis s i m) (a : ℤ) :
    (twisted a r).IsHom (twisted a v) (pullMat s f r v) :=
  (isHom_gsys_pull s f r v).tateTwist τ a

omit [DecidableEq m] in
lemma exact_cut (c : X.Cut) {l : Type} [DecidableEq l] [Fintype l]
    (u : c.high.BBasis s i l) (r : X.BBasis s i n) (v : c.low.BBasis s i m) :
    Function.Exact (pullMat s c.proj u r).mulVec (pullMat s c.incl r v).mulVec :=
  (LinearMap.exact_toMatrixOver_mulVec ..).mpr ((c.shortExact _).exact_mid _)

lemma pack_proper (h : Proper X) :
    Smooth (∐ X.X).π ∧ IsProjective (∐ X.X).π := by
  have : IsZariskiLocalAtSource @Smooth.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  exact ⟨(SFT.sigma_local_iff (P := @Smooth) _).mpr (fun j => (h j).1),
    (SFT.isProjective_sigma _).mpr (fun j => (h j).2)⟩

lemma packed [HBFinite] (a : ℤ) (r : X.BBasis s i n) {d : ℤ} (hd : ∀ j, X.deg j = d)
    (v : (single (∐ X.X)).BBasis s (i-d) m) :
    (twisted a r).Subquotient (twisted a v) := by
  let B := single (∐ X.X)
  let u := (B.shift d).finBBasis s i
  have e : d + (i-d) = i := add_sub_cancel _ _
  refine .trans (.of_epi (pull (X.pack hd) u r a) ?_)
    (.of_mono ((isHom_gsys_shift s e u v).tateTwist τ a) ?_)
  · exact (LinearMap.surjective_toMatrixOver_mulVec ..).mpr
      (X.bijective_pull_pack hd _ ℚ i).2
  · exact (LinearMap.injective_toMatrixOver_mulVec ..).mpr (B.shiftB _ _ e).injective

variable [ArchTateTheory] (a)

lemma mhs (r : X.BBasis s i n) : (twisted a r).IsMHS η :=
  isMHS_gauge ((tensorClosed_isNori s).tateTwist (isNori_gsys s r) (GSys.isNori_tate s) a)

lemma exh (r : X.BBasis s i n) : (twisted a r).Exhausts η :=
  (mhs a r).exhausts

variable [Geo.Mixed]

lemma homogeneous (hx : Proper X) (r : X.BBasis s i n)
    (d : ℤ) (hd : ∀ j, X.deg j = d) :
    (twisted a r).PureWeight η (i - d - 2*a) := by
  obtain ⟨_, _⟩ := pack_proper hx
  let v := (single (∐ X.X)).finBBasis s (i-d)
  exact ((gsys_pureWeight v).tateTwist gauge_tateAction a).subquotient (packed a r hd v)

lemma bounds (hx : Proper X) (r : X.BBasis s i n) (w : ℤ) :
    ((∀ j, i - X.deg j - 2*a ≤ w) → (twisted a r).W η w = ⊤) ∧
    ((∀ j, w < i - X.deg j - 2*a) → (twisted a r).W η w = ⊥) := by
  induction X using peelInduction generalizing n with
  | base X =>
    have p (z : ℤ) : (twisted a r).PureWeight η z := by
      obtain ⟨d, rfl⟩ : ∃ d, i - d - 2*a = z := ⟨i - z - 2*a, by omega⟩
      exact homogeneous a hx r d isEmptyElim
    exact ⟨fun _ => (p w).W_top (exh a r), fun _ => (p (w+1)).W_eq_bot (by omega)⟩
  | peel X j hj ih =>
    let c := X.peel j hj
    let u := c.high.finBBasis s i
    let v := c.low.finBBasis s i
    have pu := homogeneous (X := c.high) a (fun j => hx j.val) u (X.deg j)
      (fun q => by rw [X.eq_tip j hj q]; rfl)
    obtain ⟨top, bot⟩ := ih (fun j => hx j.val) v
    have ex := exact_cut c u r v
    constructor
    · intro e
      exact RSys.W_top_of_exact (exh a r) (pull c.proj u r a) (pull c.incl r v a) ex
        (top_unique ((pu.W_top (exh a u)).ge.trans (RSys.mono_W _ _ (e j))))
        (top (fun j => e j.val))
    · intro e
      exact RSys.W_bot_of_exact (exh a u) (pull c.proj u r a) (pull c.incl r v a) ex
        (pu.W_eq_bot (e j)) (bot (fun j => e j.val))

lemma cut_weight (hx : Proper X) (r : X.BBasis s i n)
    (d w : ℤ) (e : w + 1 = i - d - 2*a)
    {l : Type} [DecidableEq l] [Fintype l]
    (u : (X.through d).high.BBasis s i l) (v : (X.through d).low.BBasis s i m) :
    (pullMat s (X.through d).proj u r).mulVecLin.range = (twisted a r).W η w ∧
    (pullMat s (X.through d).incl r v).mulVecLin.ker = (twisted a r).W η w := by
  let c := X.through d
  have htop := (bounds (X := c.high) a (fun j => hx j.val) u w).1
    (fun j => by have : d < c.high.deg j := X.through_high d j; omega)
  have hbot := (bounds (X := c.low) a (fun j => hx j.val) v w).2
    (fun j => by have : c.low.deg j ≤ d := X.through_low d j; omega)
  have ex := exact_cut c u r v
  have ee := RSys.range_eq_W_of_exact (pull c.proj u r a) (pull c.incl r v a) ex htop hbot
  exact ⟨ee, (mat_exact_iff.mp ex).trans ee⟩

lemma weights (hx : Proper X) (r : X.BBasis s i n) : (twisted a r).GoodWeights η := by
  refine RSys.Weights.goodWeights ⟨exh a r, fun w => ?_⟩ (mhs a r)
  let d := i - (w + 1) - 2*a
  let u := (X.through d).high.finBBasis s i
  rw [← (cut_weight a hx r d w (by dsimp [d]; omega) u (finBBasis ..)).1]
  exact (pull _ u r a).range

/-- Unit subquotient forces at least one weight-zero layer to be possible. -/
lemma if_unit (hx : Proper X) (hd : GradedDimension X i)
    (r : X.BBasis s i n) (hu : (𝟙ᵣ).Subquotient (twisted a r)) :
    2*a ≤ i := by
  by_contra! h
  have htop := (bounds a hx r (-1)).1 (fun j => by have := hd.nonneg j; omega)
  exact top_ne_bot ((hu.W_top (exh a r) htop).symm.trans
    ((RSys.unit_pureWeight _ _).W_eq_bot (by decide)))

end Weights

lemma pure_source [ArchTateTheory] [Geo.Mixed] [HodgePolar]
    (hx : Proper X) (hd : GradedDimension X i) (r : X.BBasis s i n)
    {Y : GSys s m} (hs : Y.Subquotient (twisted a r)) (hw : Y.PureWeight η w) :
    ∃ (U : SchFT k) (d : ℕ) (j : ℤ), Smooth U.π ∧ IsProjective U.π ∧
      (∀ x, U.π.rdim x = d) ∧ j - 2*a = w ∧ EmbedsTwisted Y (single U) j a := by
  obtain ⟨d, e⟩ : ∃ d, w = i - d - 2*a := ⟨i - w - 2*a, by omega⟩
  -- discard terms above d (lower weights)
  let c := X.through d
  let v := c.low.finBBasis s i
  have hlow := hs.of_ker_le_W (exh a r) (pull c.incl r v a)
    (cut_weight a hx r d (w-1) (by omega) (finBBasis ..) v).2.le (hw.W_eq_bot (by omega))
  -- inside terms at most d, keep terms above d-1
  let c' := c.low.through (d-1)
  let B := c'.high
  let u := B.finBBasis s i
  have hx' : Proper c.low := fun j => hx j.val
  have hhigh := hlow.of_W_le_range (exh a v) (pull c'.proj u v a)
    (cut_weight a hx' v (d-1) w (by omega) u (finBBasis ..)).1.ge
    (hw.W_top ((exh a r).subquotient hs))
  have deg (j : B.ι) : B.deg j = d := by
    have : B.deg j ≤ d := X.through_low d j.val
    have : d - 1 < B.deg j := c.low.through_high (d-1) j
    omega
  -- pack, check dimension, split by polarizability
  let U := ∐ B.X
  have hb : Proper B := fun j => hx' j.val
  have ⟨sm, pj⟩ : Smooth U.π ∧ IsProjective U.π := pack_proper hb
  let t := (single U).finBBasis s (i-d)
  refine ⟨U, (i-d).toNat, i-d, sm, pj, ?_, e.symm, _, inferInstance, inferInstance, t, ?_⟩
  · intro x
    obtain ⟨j, y, rfl⟩ := SFT.exists_sigmaι _ x
    rw [← (Sigma.ι B.X j).rdim_π]
    have dim : ((B.X j).π.rdim y : ℤ) = i - B.deg j := hd.dim j.val.val y
    rw [deg] at dim
    rw [← dim, Int.toNat_natCast]
  · have pol := ((HodgePolar.polarizes s).polarizable U (i-d) t).tateTwist
      gauge_tateAction.weil a
    exact pol.subquotient_iff_mono.mp (hhigh.trans (packed a u deg t))

section Proper

open Cube Betti

variable {ι : Type} [LinearOrder ι] [Fintype ι]
  {C : Cube ι ⥤ SchFT k} {D : ι → (C.obj empty).X.IdealSheafData}

lemma cube_dim (h : IsClosedCube C D) (snc : (C.obj empty).π.SNC D)
    {d : ℕ} (hd : ∀ x, (C.obj empty).π.rdim x = d) :
    GradedDimension (cell C) d where
  nonneg j := by rw [cell_deg]; exact Int.natCast_nonneg _
  dim := by
    intro (j : Cube ι) x
    have := h.closed (stop j)
    have e := snc.rdim_stratum j.unop (h.ker_stop j) x
    rw [hd, (C.map (stop j)).over] at e
    have : Nat.card (↑j.unop : Set ι) = j.unop.card := by simp
    rw [this] at e
    rw [cell_deg]
    change ((C.obj j).π.rdim x : ℤ) = _
    omega

variable [AnRegular] [Poincare] [HBFinite] [KunB] [BettiPair]

lemma cube_dual (h : IsClosedCube C D) (snc : (C.obj empty).π.SNC D)
    (hp : IsProjective (C.obj empty).π)
    {d : ℕ} (hd : ∀ x, (C.obj empty).π.rdim x = d)
    {U : SchFT k} (j : U ⟶ C.obj empty)
    (hj : SFT.TruePair ((C.obj empty).closedImm (iInf D)) j)
    (u : (single U).BBasis s d n) (t : ℤ) :
    ∃ X : Cell (SchFT k), Proper X ∧ GradedDimension X d ∧
      TwistedSource (twisted t u).dual X d (d-t) := by
  refine ⟨cell C, fun q => ⟨h.smooth snc q, h.projective hp q⟩, cube_dim h snc hd,
    _, inferInstance, inferInstance, (cell C).finBBasis s d, ?_⟩
  let b := (pair ((C.obj empty).closedImm (iInf D))).finBBasis s d
  have := IsProjective.isProper (C.obj empty).π
  have := snc.smooth
  have dual := isomorphic_duality s (hj.of_proper hd) (by omega) u b
  refine .trans (Y := twisted (d-t) b) ?_ (.tateTwist _ ?_ _)
  · unfold twisted
    rw [RSys.dual_tateTwist, sub_eq_add_neg, RSys.tateTwist_add]
    exact dual.subquotient.tateTwist τ (-t)
  · exact .of_mono (isHom_gsys_pull s (toPair C _ h.factors) b _)
      ((LinearMap.injective_toMatrixOver_mulVec ..).mpr (h.qiso _ ℚ d).1)

lemma farm_dual (F : Premeasurement.Farm s)
    (u : (single F.A).BBasis s F.d n) (t : ℤ) :
    ∃ X : Cell (SchFT k), Proper X ∧ GradedDimension X F.d ∧
      TwistedSource (twisted t u).dual X F.d (F.d-t) := by
  let D := fun l : F.isB => F.D l.val
  have snc : F.X.π.SNC D := F.snc.restrict Subtype.val_injective
  have hj : SFT.TruePair (F.X.closedImm (iInf D)) (F.X.openImm F.U) := by
    refine ⟨inferInstance, inferInstance, ?_⟩
    rw [SFT.closedImm_hom, Scheme.IdealSheafData.range_subschemeι, SFT.openImm_hom, F.U.range_ι]
    ext x
    change x ∈ F.U ↔ x ∉ (iInf D).support
    rw [F.memU, Scheme.IdealSheafData.mem_support_iInf D, not_exists]
    exact ⟨fun h i => h _ i.prop, fun h i hi => h ⟨i, hi⟩⟩
  exact cube_dual (F.X.isClosedCube D) snc F.projective F.dim _ hj u t

end Proper

lemma has [Betti.AnRegular] [Betti.Poincare] [KunB] [Cube.BettiPair]
    [ArchTateTheory] [Geo.Mixed] [HodgePolar]
    (reach : Premeasurement.Harvest)
    [CharZero k] (Y : GSys s n) (hy : IsNori s Y) : HasSources Y := by
  let Z := (Y.sum Y.dual).sum 𝟙ᵣ
  have hz : IsNori s Z := .sum (.sum hy (.dual hy)) .unit
  obtain ⟨a, ⟨F, _, u, -, -, h⟩, ha⟩ :=
    ((reach s Z hz).and (Filter.eventually_ge_atTop 0)).exists
  let t := (F.r : ℤ) - a
  have aff : Z.Subquotient (twisted t u) := by
    have := h.tateTwist τ (-a)
    rwa [RSys.tateTwist_tateTwist_neg, ← RSys.tateTwist_add] at this
  obtain ⟨X, hx, dim, _, _, _, r, hs⟩ := farm_dual F u t
  have cmp : Z.dual.Subquotient (twisted (F.d-t) r) := aff.dual.trans hs
  have r1 : (F.d : ℤ) = F.r + (1 : ℤ) := by simp [Premeasurement.Farm.d]
  have nn : 0 ≤ (F.d : ℤ)-t := by omega
  -- Detect twist sign on unit in compact presentation
  have hu : (𝟙ᵣ).Subquotient Z := RSys.subquotient_sum_right ..
  have bound := if_unit (F.d-t) hx dim r (by
    have := hu.dual.trans cmp
    rwa [RSys.dual_unit] at this)
  have sy : Y.Subquotient (twisted t u) :=
    (RSys.subquotient_sum_left Y Y.dual).trans ((RSys.subquotient_sum_left _ _).trans aff)
  have cy : Y.Subquotient (twisted (F.d-t) r) := by
    have : Y.dual.Subquotient Z :=
      (RSys.subquotient_sum_right Y _).trans (RSys.subquotient_sum_left _ _)
    rw [← RSys.dual_dual Y]
    exact this.dual.trans cmp
  refine {
    top := ⟨F.A, F.d, t, (F.X.openImm F.U).smooth_π, F.affine,
      fun x => ((F.X.openImm F.U).rdim_π x).trans (F.dim _),
      by omega, _, _, _, u, sy⟩
    proper := ⟨X, F.d, F.d-t, ⟨fun j => (hx j).1, fun j => (hx j).2⟩, nn, _, _, _, r, cy⟩
    weights := (weights _ hx r).subquotient cy
    pure := ?_ }
  intro w hw
  obtain ⟨U, d, j, sm, pj, du, e, he⟩ := pure_source hx dim r cy hw
  exact ⟨U, d, j, F.d-t, sm, pj, du, nn, e, he⟩

end Sources

public theorem GenericSources.of_hypotheses [Betti.AnRegular] [Betti.Poincare]
    [KunB] [Cube.BettiPair] [ArchTateTheory] [Geo.Mixed] [HodgePolar] :
    Premeasurement.Harvest → GenericSources := fun reach => {
  has := Sources.has reach
  cut := by
    intro _ _ _ s _ h i d w a e _ _ _ _ _ _ b u
    exact (Sources.cut_weight a (fun j => ⟨h.smooth j, h.projective j⟩) b d w e u (finBBasis ..)).1
}

end OAI.NumberTheory.Transcendence.PeriodRelations.Marked
