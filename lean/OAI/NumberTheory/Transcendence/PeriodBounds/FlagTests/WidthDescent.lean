module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ColdMetric
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.WidthExtension
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.DirectSum

/-!
# Width descent across direct sums

Constant positive templates with their normalization. Projection
from register X onto register Y of comparable dimensions: use the
corresponding injections at both taps, noting the difference
in pay tends to zero. The lattice of a sum therefore indeed
is the sum of the lattices. This applies both hot and cold, so
nonnegative call discrepancy is volume-weighted: vanishing descends.

Related: CentroidCosts.Cloud (sum of wires), CentroidCosts.Stack (Hall call rule),
adapting arguments from there. Also see TileEquivalent, Ride.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

open OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice Circuit Matrix Filter Topology
open Screen GHZ

variable {ι : Type} {m : ValuedScale ι}

-- Ordered pair (positive template test point).
structure Plus where
  b : ℝ
  t : ℝ
  le : b ≤ t

namespace Plus

abbrev tr (p : Plus) (X : Safe m) := Track.curtainAt X p.b p.t

lemma lit (p : Plus) (X : Safe m) : (p.tr X).NormalizedTrack :=
  Track.lit_curtain _ (fun _ => p.le) _ _

variable (p : Plus) {X Y : Safe m}

lemma pay_diff (fit : m.Fits Y.bulk X.bulk) (k : m.Fits X.bulk Y.bulk) :
    Tendsto (fun i => ((p.tr X).tile i).pay - ((p.tr Y).tile i).pay) m.U (𝓝 0) := by
  have l := (((m.step_zero.const_mul p.t).sub (m.step_zero.const_mul p.b)).div_const 2).mul
    (fit.limit.log (fit.ratio_pos k).ne')
  simp only [mul_zero, sub_self, zero_div, zero_mul] at l
  apply l.congr
  intro i
  let a := (p.t * m.step i - p.b * m.step i) / 2
  change a * Real.log (Y.dim i / X.dim i) =
    -(a * Real.log (X.dim i)) - -(a * Real.log (Y.dim i))
  rw [Real.log_div (Y.dim_pos i).ne' (X.dim_pos i).ne']
  ring

-- Probe equation at finite level.
private lemma cut {U V : Type} [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
    (a b : ℝ) (j : V ↪ U) (z : ℂ) :
    (z • (show Matrix V (V × V) ℂ from (Tile.curtain V a b).gen.mat)) * probe (Prod.map j j) =
      probe j * (z • (show Matrix U (U × U) ℂ from (Tile.curtain U a b).gen.mat)) := by
  rw [smul_mul, Matrix.mul_smul, probe_mul]
  congr 1
  ext v l
  classical
  dsimp only
  erw [Matrix.mul_apply, Finset.sum_eq_single (v,v)]
  · simp [Tile.curtain_mat,probe_apply,eq_comm]
  · intro i _ ne; rw [Tile.curtain_mat, ite_eq_right ne, zero_mul]
  · simp

section

variable (s : Screen m)

lemma follow_fit (fit : m.Fits Y.bulk X.bulk) :
    s.C.Fits (s.row Y).bulk (s.row X).bulk :=
  ⟨_,fit.limit.comp s.follows⟩

lemma follow_ratio (fit : m.Fits Y.bulk X.bulk) :
    s.C.ratio (s.row Y).bulk (s.row X).bulk = m.ratio Y.bulk X.bulk :=
  (fit.limit.comp s.follows).limUnder_eq

lemma proj [Hot] (fit : m.Fits Y.bulk X.bulk) (k : m.Fits X.bulk Y.bulk)
    (j : ∀ i, Y i ↪ X i) :
    (s.display (p.tr X)).Arrow ((s.display (p.tr Y)).rescale (follow_fit s fit))
      (fun l => probe (j (s.atIndex l))) := by
  let x := s.play (p.tr X)
  let y := s.play (p.tr Y)
  let z := y.shift (fun l => (x.tile l).pay - (y.tile l).pay)
  have e : z.lat s.C = s.display (p.tr Y) :=
    (Track.lat_shift s.C y ((p.pay_diff fit k).comp s.follows)).trans (shift_zero _)
  rw [← e, Track.lat, ← Scroll.lat_rescale]
  change (x.briq.scroll.lat s.C).Arrow _ _
  apply Scroll.Lit.arrow
  apply Scroll.lit_zero_budget
  refine .of_forall fun l => ⟨probe (Prod.map (j (s.atIndex l)) (j (s.atIndex l))), ?_, ?_⟩
  · exact low_probe (Function.Injective.prodMap (j (s.atIndex l)).injective (j _).injective)
      (fun _ _ _ h => ⟨fun k => congrArg (j _) (h.1 k), fun k => congrArg (j _) (h.2 k)⟩)
  · change (x.briq.gen l).pp.Action (z.briq.gen l).pp _ _
    intro w _ hv
    rw [PP.sol_pp] at hv ⊢
    rw [mulVec_mulVec, ← hv, mulVec_mulVec]
    have hz : (z.tile l).pay = (x.tile l).pay := add_sub_cancel ..
    simp only [Track.briq, load, hz]
    exact congrArg (· *ᵥ w) (cut _ _ (j _) _)

end

variable [ColdSwitchLaws]

lemma sum (s : Screen m)
    (l : m.Fits (X.sum Y).bulk X.bulk)
    (r : m.Fits (X.sum Y).bulk Y.bulk) :
    s.display (p.tr (X.sum Y)) = stack (s.display (p.tr X)) (s.display (p.tr Y)) := by
  apply eq_of_le_of_vol
  · classical
    erw [stack, AmbientLattice.le_sum (X := (s.row X).toFrame) (Y := (s.row Y).toFrame)]
    refine ⟨(p.proj s (fits_inl ..) l (fun _ => .inl)).congr (.of_forall fun _ => ?_),
      (p.proj s (fits_inr ..) r (fun _ => .inr)).congr (.of_forall fun _ => ?_)⟩
    all_goals
      ext i (j|j)
      all_goals simp [probe_apply,one_apply]
    · exact if_congr ⟨Sum.inl.inj,congrArg _⟩ rfl rfl
    · exact if_congr ⟨Sum.inr.inj,congrArg _⟩ rfl rfl
  · have v (Z : Safe m) : vol (s.display (p.tr Z)) = algebraMap ℝ _ 0 := by
      rw [map_zero]
      exact (p.lit _).vol_showOn s
    rw [stack, AmbientLattice.vol_sum, AmbientLattice.vol_rescale _ (v X), AmbientLattice.vol_rescale _ (v Y), v]
    simp

end Plus

abbrev Plus.point [OperatorBounds] (p : Plus) (s : Screen m) (X : Safe m) :=
  s.view (p.tr X)

namespace Year

def Formed [OperatorBounds] (s : Screen m) (X : Safe m) : Prop :=
  ∀ p : Plus, s.InFrame (p.tr X)

variable [ColdSwitchLaws] {X Y : Safe m} {s : Screen m}
variable (p q : Plus) (r : ℝ)

abbrev cost (s : Screen m) (X : Safe m) :=
  call (p.point s X) (q.point s X) r

open OAI.Analysis

lemma cost_sum
    (x : Formed s X) (y : Formed s Y) (z : Formed s (X.sum Y))
    (l : m.Fits (X.sum Y).bulk X.bulk)
    (k : m.Fits (X.sum Y).bulk Y.bulk) :
    cost p q r s (X.sum Y) =
      cost p q r s X * m.ratio X.bulk (X.sum Y).bulk +
      cost p q r s Y * m.ratio Y.bulk (X.sum Y).bulk := by
  unfold cost Plus.point
  rw [← liftH_inj (H := OAI.Analysis.RealGerm s.C.U), (z p).call (z q), map_add]
  rw [p.sum s l k,q.sum s l k,stack,stack,AmbientLattice.call_sum,
    AmbientLattice.call_rescale _ ((x p).call (x q) r).symm,
    AmbientLattice.call_rescale _ ((y p).call (y q) r).symm,
    ← Plus.follow_ratio (X := X.sum Y) (Y := X) s (fits_inl ..),
    ← Plus.follow_ratio (X := X.sum Y) (Y := Y) s (fits_inr ..)]
  rfl

lemma cost_equiv (x : Formed s X) (e : ∀ i, X i ≃ Y i) :
    cost p q r s X = cost p q r s Y := by
  unfold cost Plus.point
  rw [(s.link_curtain e ..).view (x p), (s.link_curtain e ..).view (x q)]
  exact congrFun (Twist.call_enter ..).symm _

lemma pad (x : Formed s X) (y : Formed s Y) :
    dist (cost p q r s X) (cost p q r s (X ◇ Y)) ≤ dist (p.point s Y) (q.point s Y) := by
  have e (a : Plus) : a.point s (X ◇ Y) = s.view ((a.tr X).prod (a.tr Y)) :=
    s.view_eq (s.display_curtain_prod ..).symm
  unfold cost
  rw [e p, e q]
  change dist (call (s.view _) (s.view _) r) _ ≤ _
  rw [← (x p).call_prod (x q) (y p)]
  apply (dist_call_le ..).trans
  rw [dist_self,zero_add,dist_self,add_zero]
  exact le_of_eq ((x q).dist_left (y p) (y q))

open Tensor.Flat

lemma coldFrame {n : ColdModel m} {v} (h : n.RealizesProfiles v) {c} (hx : X.HasRate c) :
    ColdFrame n (p.tr X) := by
  refine ⟨p.lit X, ?_⟩
  unfold Plus.tr
  rw [← solo_curtain (hue X) p.le]
  obtain ⟨e,eq⟩ := Deck.plays_solo X (hue X) (p.b,p.t)
  rw [← eq, Screen.InFrame, show n.screen.display e.track = _ from h.eq_pick e]
  exact h.frame _ hx _

variable {C : PriceSystem ι} {N : ColdModel C.mood} {v : ι → Profile}

def gap (C : PriceSystem ι) (N : ColdModel C.mood) (X : Safe C.mood) :=
  cost p q r N.screen X - cost p q r (live C) X

def w :=
  Real.sqrt (((p.b-q.b)^2 + (p.t-q.t)^2)/2)

variable [Slate] {A B : Safe C.mood} (h : PairingV C N v)
include h

lemma nonneg {c} (hx : A.HasRate c) : 0 ≤ gap p q r C N A :=
  sub_nonneg.mpr (h.call_le (coldFrame _ h.toRealizesProfiles hx) (coldFrame _ h.toRealizesProfiles hx) r)

omit [Slate] in
lemma cold {c} (hx : A.HasRate c) : Formed N.screen A :=
  fun _ => (coldFrame _ h.toRealizesProfiles hx).frame

lemma hot {c} (hx : A.HasRate c) : Formed (live C) A :=
  fun _ => h.live_frame (coldFrame _ h.toRealizesProfiles hx)

def test : Block.Test C.mood (2 * w p q) where
  val X _ := gap p q r C N X
  equiv hx _ e :=
    congrArg₂ (· - ·) (cost_equiv p q r (cold h hx.hasRate) e)
      (cost_equiv p q r (hot h hx.hasRate) e)
  pad {X Y} hx hy := by
    have d : dist (p.point N.screen Y) (q.point N.screen Y) = w p q * Real.sqrt Y.rate := by
      rw [← Real.sqrt_sq dist_nonneg, h.toRealizesProfiles.shiny.spot hy p.le q.le]
      unfold w
      rw [← Real.sqrt_mul' _ hy.nonneg]
      congr 1
      ring
    have k : dist (p.point (live C) Y) (q.point (live C) Y) ≤
        dist (p.point N.screen Y) (q.point N.screen Y) :=
      h.dist_le (coldFrame _ h.toRealizesProfiles hy.hasRate) (coldFrame _ h.toRealizesProfiles hy.hasRate)
    rw [mul_assoc, two_mul, ← d]
    exact (dist_sub_sub_le ..).trans (add_le_add
      (pad p q r (cold h hx.hasRate) (cold h hy.hasRate))
      ((pad p q r (hot h hx.hasRate) (hot h hy.hasRate)).trans k))

lemma cut : (test p q r h).Cut := by
  intro X Y hx hs M k e
  change gap p q r C N X = 0
  change gap p q r C N (X.sum Y) = 0 at e
  have dim i : (X.sum Y).dim i = X.dim i + Y.dim i := Frame.dim_sum ..
  have hy := hs.hasRate.of_le (Y := Y) (.of_forall fun i => by
    rw [dim]
    exact le_add_of_nonneg_left (X.dim_pos i).le)
  have l : C.Fits (X.sum Y).bulk X.bulk :=
    Pace.fits_of_bound (C := 1+M) (.of_forall fun i =>
      (div_le_iff₀ (X.dim_pos i)).mpr (by
        change (X.sum Y).dim i ≤ _
        rw [dim,add_mul,one_mul]
        exact add_le_add le_rfl (k i).2))
  have d : C.Fits (X.sum Y).bulk Y.bulk :=
    l.trans (Pace.fits_of_le fun i => (k i).1)
  have t : gap p q r C N X * C.ratio X.bulk (X.sum Y).bulk +
      gap p q r C N Y * C.ratio Y.bulk (X.sum Y).bulk = 0 := by
    rw [← e, gap,gap,gap,
      cost_sum p q r (cold h hx.hasRate) (cold h hy) (cold h hs.hasRate) l d,
      cost_sum p q r (hot h hx.hasRate) (hot h hy) (hot h hs.hasRate) l d]
    ring!
  exact (mul_eq_zero.mp (((add_eq_zero_iff_of_nonneg
    (mul_nonneg (nonneg p q r h hx.hasRate) (fits_inl ..).ratio_nonneg)
    (mul_nonneg (nonneg p q r h hy) (fits_inr ..).ratio_nonneg)).mp t).1)).resolve_right
      ((fits_inl ..).ratio_pos l).ne'

lemma spot_iff (hx : A.Warm) :
    (live C).Spot A ↔ ∀ p q r, (test p q r h).val A hx = 0 := by
  have b (p : Plus) := coldFrame p h.toRealizesProfiles hx.hasRate
  have g (p q : Plus) := h.toRealizesProfiles.shiny.spot hx p.le q.le
  constructor
  · intro f p q r
    refine sub_eq_zero.mpr (congrFun (((h.dist_iff (b p) (b q)).mp ?_).1.symm) r)
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ((f p.le q.le).trans (g p q).symm)
  · intro e a u c w ha hc
    let p : Plus := ⟨a,u,ha⟩
    let q : Plus := ⟨c,w,hc⟩
    have d := (h.dist_iff (b p) (b q)).mpr
      ⟨funext (fun r => (sub_eq_zero.mp (e p q r)).symm),
       funext (fun r => (sub_eq_zero.mp (e q p r)).symm)⟩
    exact (congrArg (· ^ 2) d).trans (g p q)

lemma all {L : ℕ} (ha : C.fire.Allows L) (hl : 1 < L)
    (dense : ∀ a b : ℝ, 0 ≤ a → a < b →
      ∃ X : Safe C.mood, X.Warm ∧ a ≤ X.rate ∧ X.rate ≤ b ∧ (live C).Spot X)
    (X : Safe C.mood) (hx : X.Warm) : (live C).Spot X := by
  refine (spot_iff h hx).mpr fun p q r =>
    (test p q r h).zero_of_dense (cut p q r h) (by unfold w; positivity) ha hl ?_ _ hx
  intro a b al ah
  obtain ⟨Y,hy,l,u,g⟩ := dense _ _ al ah
  exact ⟨Y,hy,l,u,(spot_iff h hy).mp g ..⟩

end Year
end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
