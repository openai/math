module

import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.Relative
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Assumptions
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Ambient
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.SingleSite
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.WireEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.GateCriteria
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Isometries
import OAI.NumberTheory.Transcendence.MatrixApprox.Factor
import OAI.NumberTheory.Transcendence.Shared.Rank

/-!
# Thin bottlenecks for row actions

Adapted from SurfaceEnergy JetCost Rank and Ledger, using their
argument for both places to bound relative law tail
directly. Compare MatrixIso Quiet for close / sparse actions (including same
final entrywise permutation step), VolumeComparison Skip Act on strip preservation,
MetricCompletion Tint (NegligiblePermutation target), Spectrum Amp depth_switch on Gram diagonalization.
See those sources for credits.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice OAI.NumberTheory.Transcendence.Schanuel.Presentation
open Filter Topology Matrix

variable {ι : Type}

namespace AmbientLattice
variable [Hot] {C : PriceSystem ι} {d : Bulk ι} {X Y : Frame ι}

public lemma merge_rank (x : AmbientLattice C d X) (y : AmbientLattice C d Y)
    (R : Mats Y X) {r : ℝ} (hr : 0 ≤ r) :
    vol (x.merge y R) ≤ vol ((shift x (-r)).merge y R) +
      OAI.Analysis.trim C.ultra (fun i => r * (R i).rank / d i) := by
  let Z : Frame ι := .mk fun i => Fin (R i).rank
  obtain ⟨L,P,e⟩ : ∃ (L : Mats Y Z) (P : Mats Z X), ∀ i, L i * P i = R i := by
    choose L P e using fun i => MatrixApprox.factor_rank (R i)
    exact ⟨L,P,e⟩
  have card (i) : Fintype.card (Z i) = (R i).rank := Fintype.card_fin _
  have s (i) : Surj (P i) := by
    refine (surjective_mulVec_iff_rank _).mpr ((P i).rank_le_card_height.antisymm ?_)
    rw [card, ← e]; exact rank_mul_le_right ..
  have dim (i) : Z.dim i = (R i).rank := congrArg _ (card i)
  have m (x : AmbientLattice C d X) : x.merge y R = (x.push Z P s).merge y L := by
    apply eq_of_forall_ge_iff
    intro
    rw [merge_le, merge_le, push_arrow, funext e]
  rw [m, m, push_shift]
  generalize x.push Z P s = z
  simp_rw [← dim]
  have v := vol_shift (shift z (-r)) r
  rw [neg_shift_cancel] at v
  have g := le_guardAlong.mp (le_refl ((shift z (-r)).guardAlong y L))
  have k := vol_mono (le_guardAlong.mpr ⟨g.1.trans (shift_le z (by simpa)), g.2⟩)
  linarith only [k, v, defect z y L, defect (shift z (-r)) y L]

public lemma merge_same {x : AmbientLattice C d X} {y : AmbientLattice C d Y} {M R : Mats Y X}
    (h : x.Arrow y (M - R)) : x.merge y M = x.merge y R :=
  eq_of_forall_ge_iff fun z => by
    rw [merge_le, merge_le]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨by simpa using a.add (h.post b).neg,b⟩
    · rintro ⟨a,b⟩
      exact ⟨by simpa using (h.post b).add a,b⟩

public lemma gap_rank (x : AmbientLattice C d X) (y : AmbientLattice C d Y) (M : Mats Y X)
    (s : ∀ i, Surj (M i)) {R : Mats Y X} (h : x.Arrow y (M - R)) {r σ : ℝ}
    (rk : ∀ b > σ, ∀ᶠ i in C.U, ((R i).rank : ℝ) / d i ≤ b) (hr : 0 ≤ r) :
    gap (x.push Y M s) y ≤ call y (x.push Y M s) r + liftH (r * σ) := by
  rw [call_eq_gap, ← push_shift, gap, gap,
    ← merge_eq_sup, ← merge_eq_sup, merge_same h,
    merge_same (h.pre (shift_le _ (by simpa))),
    sub_add_eq_add_sub, sub_le_sub_iff_right]
  refine (merge_rank x y R hr).trans (add_le_add le_rfl ?_)
  rw [liftH_ht, ← OAI.Analysis.trim_const, OAI.Analysis.trim_le_iff]
  intro ε hε
  obtain ⟨δ,hδ,e⟩ := exists_pos_mul_lt hε r
  filter_upwards [rk (σ + δ) (lt_add_of_pos_right _ hδ)] with i hi
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left hi hr).trans_lt (by rw [mul_add]; gcongr)

end AmbientLattice

namespace Twist

section
variable [Hot] (C : PriceSystem ι) {X Y : Safe C.mood}
  (g k : Twist X Y) (a : g.Active C) (b : k.Active C)

public lemma gap_rank (x : Room C X) (y : Room C Y)
    {R : Mats Y.toFrame X} {r σ : ℝ}
    (rk : ∀ c > σ, ∀ᶠ i in C.U, ((R i).rank : ℝ) / Y.dim i ≤ c) (hr : 0 ≤ r)
    (h : (x.val.rescale (by rw [g.bulk_eq]; exact C.fits_refl _)).Arrow y.val (g.mat - R)) :
    gap (g.enter C a x) y ≤ call y (g.enter C a x) r + r * σ := by
  rw [← liftH_le (H := OAI.Analysis.RealGerm C.ultra), Component.liftH_gap, map_add, Component.liftH_call]
  exact AmbientLattice.gap_rank _ _ g.mat g.surj h rk hr

private lemma sparse_le
    (rk : ∀ c > (0 : ℝ), ∀ᶠ i in C.U, ((g.mat i - k.mat i).rank : ℝ) / Y.dim i ≤ c)
    (x : Room C X) : g.enter C a x ≤ k.enter C b x := by
  apply gap_le_zero.mp
  refine ge_of_tendsto (CentroidCosts.call_decay (k.enter C b x) (g.enter C a x)) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  have q := g.gap_rank C a x (k.enter C b x) (R := g.mat - k.mat) rk hr
  rw [sub_sub_cancel, mul_zero, add_zero] at q
  exact q (AmbientLattice.arrow_push ..)

public lemma enter_sparse
    (rk : ∀ c > (0 : ℝ), ∀ᶠ i in C.U, ((g.mat i - k.mat i).rank : ℝ) / Y.dim i ≤ c)
    (x : Room C X) : g.enter C a x = k.enter C b x := by
  refine le_antisymm (g.sparse_le C k a b rk _) (k.sparse_le C g b a ?_ x)
  intro c hc
  filter_upwards [rk c hc] with i hi
  rw [← neg_sub (g.mat i), div_le_iff₀ (Y.dim_pos i)]
  exact MatrixApprox.LowRank.neg ((div_le_iff₀ (Y.dim_pos i)).mp hi)

end

public lemma act_sparse {κ : Kind} [ClosureTheory] (C : PriceSystem ι) {X Y : Safe C.mood}
    (g k : Twist X Y) (a : g.Active C) (b : k.Active C)
    (rk : ∀ c > (0 : ℝ), ∀ᶠ i in C.U, ((g.mat i - k.mat i).rank : ℝ) / Y.dim i ≤ c)
    (x : Zone κ C X) : g.act C a x = k.act C b x :=
  Zone.ext (congrArg Component.val (g.enter_sparse C k a b rk x.point))

end Twist

section
variable [Hot] {C : PriceSystem ι} {X : Safe C.mood}

private lemma on_strip {x y : Ground C X} {s : ℝ}
    (hx : Strip x (zeroPt C X) s) (hy : Strip y (zeroPt C X) s)
    {E : Mats X.toFrame X} (h : C.Tariff E (-(2*s))) : x.Arrow y E := by
  have k := AtomicWire.zeroPt_arrow C X X (C.fits_refl _) h
  rw [AmbientLattice.rescale_self] at k
  exact ((k.shift s).pre hx.1).post (by
    rw [shift_shift, show -(2*s) + s = -s by ring]; exact hy.lower)

private lemma Twist.move_strip (g : Twist X X) {x y : Ground C X}
    {s : ℝ} (h : Strip x y s) : Strip (g.move C x) (g.move C y) s := by
  simpa only [Strip, ← move_shift, move_le_move] using h

/-- The motions coincide on the strip if their matrix difference
has sufficiently small norm and one motion fixes the origin
and the volumes agree. -/
public lemma Twist.agree_strip (g k : Twist X X) {s : ℝ}
    (hk : k.move C (zeroPt C X) = zeroPt C X)
    (hg : vol (g.move C (zeroPt C X)) = 0)
    (h : C.Tariff (g.mat - k.mat) (-(2*s)))
    {x : Ground C X} (hx : Strip x (zeroPt C X) s) :
    g.move C x = k.move C x := by
  apply eq_of_le_of_vol
  · have hy := k.move_strip hx
    rw [hk] at hy
    have e := on_strip hx hy h
    rw [move, AmbientLattice.rescale_self] at e
    rw [move, move, AmbientLattice.rescale_self, AmbientLattice.push_le]
    simpa using e.add (x.arrow_push _ k.mat k.surj)
  · have e := (k.vol_sub_move C x (zeroPt C X)).trans (g.vol_sub_move C x (zeroPt C X)).symm
    rw [hk, hg, IsOrigin.vol_origin (o := zeroPt C X)] at e
    simpa using e.le

public lemma Twist.displacement_strip (g : Twist X X) {s A : ℝ}
    (h : C.Tariff g.mat A) (k : C.Tariff g.back A)
    {x : Ground C X} (hx : Strip x (zeroPt C X) s) :
    Strip (g.move C x) x (2*s + A) :=
  (show s + A + s = 2*s + A by ring) ▸
    ((g.move_strip hx).trans (g.hedge C h k)).trans hx.symm

public lemma Twist.rank_gap_strip (g : Twist X X) (a : g.Active C)
    {s L σ : ℝ} {x : Room C X}
    (hx : Strip x (roomO C X) s) (hi : Strip (g.enter C a x) x L)
    {R : Mats X.toFrame X}
    (rk : ∀ c > σ, ∀ᶠ i in C.U, ((R i).rank : ℝ) / X.dim i ≤ c)
    (h : C.Tariff (g.mat - 1 - R) (-(2*s))) :
    gap (g.enter C a x) x ≤ L * σ := by
  have e := on_strip (x := x.val) (y := x.val) hx hx h
  rw [sub_right_comm] at e
  have b := g.gap_rank C a x x rk hi.nonneg
  rw [call_eq_zero.mpr hi.1, zero_add, AmbientLattice.rescale_self] at b
  exact b (by simpa using e.add (AmbientLattice.arrow_one x.val))

public lemma Twist.rank_dist_strip (g : Twist X X) (a : g.Active C)
    {s A σ : ℝ} {x : Room C X}
    (hx : Strip x (roomO C X) s) (f : C.Tariff g.mat A) (b : C.Tariff g.back A)
    {R R' : Mats X.toFrame X}
    (rk : ∀ c > σ, ∀ᶠ i in C.U, ((R i).rank : ℝ) / X.dim i ≤ c)
    (h : C.Tariff (g.mat - 1 - R) (-(2*s)))
    (rk' : ∀ c > σ, ∀ᶠ i in C.U, ((R' i).rank : ℝ) / X.dim i ≤ c)
    (h' : C.Tariff (g.back - 1 - R') (-(2*s))) :
    dist (g.enter C a x) x ^ 2 ≤ 2 * σ * (2*s + A)^2 := by
  have inv : gap x (g.enter C a x) = gap (g.inv.enter C a.inv x) x := by
    rw [← liftH_inj (H := OAI.Analysis.RealGerm C.ultra), Component.liftH_gap, Component.liftH_gap,
      val_enter, val_enter, ← g.inv.gap_move, move_inv_move]
  have hi : Strip (g.enter C a x) x (2*s + A) :=
    g.displacement_strip f b (x := x.val) hx
  refine hi.dist_sq_le.trans ?_
  rw [inv]
  have l := g.rank_gap_strip a hx hi rk h
  have r := g.inv.rank_gap_strip a.inv hx
    (g.inv.displacement_strip b f (x := x.val) hx) rk' h'
  exact (mul_le_mul_of_nonneg_left (add_le_add l r) hi.nonneg).trans (by apply le_of_eq; ring)

end

open OAI.NumberTheory.Transcendence.Schanuel.Circuit

public lemma Hall.run_perm_small [OperatorBounds] (C : PriceSystem ι) (X : Safe C.mood)
    (e : ∀ i, Equiv.Perm (X i))
    (h : Tendsto (fun i => (Nat.card {x // e i x ≠ x} : ℝ) / X.dim i) C.U (𝓝 0))
    (x : Hall C X) : run (AdmissibleGate.perm e) x = x := by
  let g : AdmissibleGate X X := AdmissibleGate.perm e
  rw [← g.act_hall, AdmissibleGate.act, Twist.act_sparse C _ (.ident X) _ (Twist.active_ident ..)]
  · exact Zone.ext (Twist.move_ident C x.val)
  · intro c hc
    filter_upwards [h.eventually (ge_mem_nhds hc)] with i hi
    refine le_trans (div_le_div_of_nonneg_right ?_ (X.dim_pos i).le) hi
    rw [Nat.card_eq_fintype_card]
    change MatrixApprox.LowRank _ ((e i).pmat ℂ - 1)
    refine MatrixApprox.LowRank.of_cols _ fun k j ne => ?_
    have : e i j = j := not_not.mp ne
    simp [Equiv.pmat_apply', this, Matrix.one_apply]

open scoped ComplexOrder in
open Spectrum in
public lemma sparse_pitches {X : Type} [Fintype X] [DecidableEq X]
    {M : Matrix X X ℂ} (s : LogSVD M) :
    Fintype.card {x // s.pitch x ≠ 0} ≤ 2 * (M - 1).rank := by
  classical
  have e : s.leftᴴ * s.left = 1 := mul_eq_one_comm.mp s.left_mul
  calc
    _ = (keys (s.pitch + s.pitch) - 1).rank := by
      rw [keys, ← diagonal_one, diagonal_sub, rank_diagonal]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by
        simp only [Ne, sub_eq_zero, Complex.ofReal_eq_one, Real.exp_eq_one_iff, Pi.add_apply,
          ← two_mul, mul_eq_zero, OfNat.ofNat_ne_zero, false_or])
    _ = (s.leftᴴ * (M * Mᴴ - 1) * s.left).rank := by
      conv_rhs => rw [s.gram, mul_sub, sub_mul, mul_one, ← mul_assoc, ← mul_assoc, e, one_mul,
        mul_assoc, e, mul_one]
    _ ≤ (M * Mᴴ - 1).rank := (rank_mul_le_left ..).trans (rank_mul_le_right ..)
    _ = ((M - 1) * Mᴴ + (M - 1)ᴴ).rank := by simp [sub_mul]
    _ ≤ _ := by
      rw [two_mul]
      exact (MatrixApprox.rank_add_le ..).trans (add_le_add (rank_mul_le_left ..)
        (rank_conjTranspose _).le)

end OAI.NumberTheory.Transcendence.PeriodBounds
