module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Ribbon.Scene
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Ribbon.Audience
public import OAI.NumberTheory.Langlands.PNT.Diff
public import OAI.NumberTheory.Langlands.PlacesContactSum
import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Pulse
import OAI.NumberTheory.Langlands.RamPrimes
import OAI.NumberTheory.Langlands.FinPlace.PrimeWeight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.ContactTotal

/-!
# Local estimate on a folded pitch
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Langlands.BlochKato

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Ribbon

open _root_.MeasureTheory ArithmeticIntersections Price Phi Probe Pressure
open scoped BigOperators NNReal

set_option autoImplicit false

variable {F : GField}
variable {K : GField} {D : Hub} {b : Glimmer D}
variable {B : Base} [B.R.Full]

namespace Scene
variable (s : Scene B b K)

def bill (p : Nat.Primes) (I : Type) [Fintype I] :=
  s.P.bill (s.S.X s.w) (s.S.slot s.w) K (B.prime p).canSpec (I := I)

def Screen (v : FinPlace K) (C : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I], Estimate b.m v (ratePlan b s.δ v.p) s.f s.T s.N C s.r (s.bill v.p I)

def localCap (v : FinPlace K) : ℝ :=
  s.r ^ 2 / 2 * (b.m.energy * 𝔼 g, s.L.u g ^ 2 *
    (ratePlan b s.δ v.p (s.L.j g) - pdiff v * m2 s.f))

def reclaimed (p : Nat.Primes) (L : Phi.Split K) (k : Fin s.N) : ℝ :=
  s.W.loss p L (s.ticket k 0) - s.W.loss p L (s.ticket k s.f)

open scoped Classical

variable {s}
variable {v : FinPlace K} {C : ℝ} {A : Audience b K}
  (h : s.Screen v C) (G : A.Good v.p C⁻¹) (e : A.L = s.L)
include e G

lemma tray_eq (c k f) :
    s.W.tray v.p A.split A.cell c (s.ticket k f) =
      s.bill v.p _ (A.fold c) ((A.fold c).age b.m s.r (s.θ k) f) := by
  suffices (fun i : A.Row c => s.W.legs A.split (s.ticket k f) i.val) =
      s.P.slits _ (s.S.slot s.w) K (A.fold c) ((A.fold c).age b.m s.r (s.θ k) f) from
    congrArg ((B.prime v.p).canSpec.loss s.W.Z) this

  funext i
  unfold Wheel.legs Wheel.leg IndepPair.wound Panel.slits
  refine iSup_congr fun t => ?_
  have prof :
      ((s.ticket k f (A.split.r i.val)).b t).toNNReal • A.split.a i.val =
        (A.fold c).leg K i ((A.fold c).age b.m s.r (s.θ k) f i t) := by
    rw [G.fold_leg, Fold.age, G.fold_A, mul_right_comm]
    exact A.leg_scale _ _
  have ticket :
      (s.ticket k f (A.split.r i.val)).m = s.P.raw ((A.fold c).g i) := by
    change s.P.raw (s.L.j _) = s.P.raw (A.L.j _)
    rw [e]
    rfl
  beta_reduce
  rw [prof, ticket]

include h

lemma tray_rebate (c) :
    (𝔼 k, (s.W.tray v.p A.split A.cell c (s.ticket k 0) -
      s.W.tray v.p A.split A.cell c (s.ticket k s.f))) ≤
    s.r ^ 2 / 2 * ∑ i : A.Row c, A.A i ^ 2 * (A.leg i 1).moment *
      (ratePlan b s.δ v.p (A.L.j (A.g i)) - pdiff v * m2 s.f) := by
  simp_rw [tray_eq G e, Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin]
  have est := h (A.Row c) (A.fold c) (G.fold_valid c) (G.hall.small c)
  rw [← Fin.sum_univ_eq_sum_range] at est
  simpa only [G.fold_A, G.fold_leg] using! est

variable [Kit] [B.Regular] [B.R.Excess] [B.R.Ambient]

lemma reclaim (gs : s.Good) :
    𝔼 k, s.reclaimed v.p A.split k ≤ s.localCap v := by
  have hg : A.split.Good s.L.lane := by
    rw [← e]; exact G.split_good
  have each k : s.reclaimed v.p A.split k ≤
      ∑ c, (s.W.tray v.p A.split A.cell c (s.ticket k 0) -
        s.W.tray v.p A.split A.cell c (s.ticket k s.f)) := by
    rw [Finset.sum_sub_distrib]
    exact sub_le_sub
      (gs.wheel.loss_base gs.shape hg G.separates (gs.base_bounds k) (by intros; rfl)).le
      (gs.wheel.loss_bound gs.shape hg _ _ (gs.tickets k))
  refine (Finset.expect_le_expect (fun k _ => each k)).trans ?_
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum (fun c _ => tray_rebate h G e c)).trans_eq ?_
  rw [← Finset.mul_sum]
  let q g := ratePlan b s.δ v.p (A.L.j g) - pdiff v * m2 s.f
  rw [localCap, ← e]
  exact congrArg _ ((Fintype.sum_fiberwise A.cell
    (fun i => A.A i ^ 2 * (A.leg i 1).moment * q (A.g i))).trans (G.energy q))

omit G e

lemma Screen.exists_split (gs : s.Good) (hc : 0 < C) :
    ∃ L : Phi.Split K, L.Good s.L.lane ∧ L.Narrow v.p ∧
      𝔼 k, s.reclaimed v.p L k ≤ s.localCap v := by
  obtain ⟨H, hH⟩ := Hall.exists_hall gs.lineup.pulse (logPrime_pos v.p)
    (inv_pos.mpr hc)
  let A : Audience b K := ⟨s.L, H⟩
  have G : A.Good v.p C⁻¹ := ⟨gs.lineup, hH⟩
  exact ⟨_, G.split_good, G.split_narrow, reclaim h G rfl gs⟩

end Scene
end OAI.NumberTheory.Langlands.GaloisReciprocity.Ribbon

/-!
# Compensated receipt and its budget
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Ribbon

open _root_.MeasureTheory ArithmeticIntersections Price Phi Probe Pressure
open scoped BigOperators NNReal

set_option autoImplicit false

variable {F : GField}
variable {K : GField} {D : Hub} {b : Glimmer D}
variable {B : Base} [B.R.Full]

structure Covers (b : Glimmer D) (K : GField) (bad : Finset Nat.Primes) : Prop where
  ram : ramPrimes K ⊆ bad
  toll (p) : p ∉ bad → b.m.toll p = .ordinary 0
  wide {p} : p ∉ bad → b.m.D ≤ logPrime p

lemma exists_covers (hb : b.m.Good b.ℓ) (K : GField) :
    ∃ bad, Covers b K bad := by
  have hs : {p | b.m.toll p ≠ .ordinary 0}.Finite := hb.cofinite
  have hw : {p | logPrime p ≤ b.m.D}.Finite :=
    ((finite_primeTime_le b.m.D).image Prod.fst).subset fun p hp =>
      ⟨(p, 1), by simpa using hp, rfl⟩
  let u := ((finite_ramPrimes K).union hs).union hw
  refine ⟨u.toFinset, ?_, ?_, ?_⟩
  · intro p hp
    exact u.mem_toFinset.mpr (.inl (.inl hp))
  · exact fun p hp => by_contra fun h => hp (u.mem_toFinset.mpr (.inl (.inr h)))
  · exact fun hp => le_of_not_gt fun h => hp (u.mem_toFinset.mpr (.inr h.le))

lemma exists_above (K : GField) (p) : ∃ v : FinPlace K, v.p = p := by
  obtain ⟨v, hv, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((FinPlace.sum_weight_placesOver K p).trans_ne one_ne_zero)
  exact ⟨v, (v.mem_placesOver _).mp hv⟩

def above (K : GField) (p) := (exists_above K p).choose

lemma p_above (K : GField) (p) : (above K p).p = p :=
  (exists_above K p).choose_spec

variable {bad : Finset Nat.Primes}

lemma Covers.sum_diff [PNT.PDiffLaws] [LocalContactSum] (cov : Covers b K bad) :
    (∑ p ∈ bad, pdiff (above K p)) = logRD K := by
  simp only [pdiff, finsum_eq_sum_of_fintype, sum_contact_eq_pDiff, p_above]
  exact (log_root_eq_sum cov.ram).symm

namespace Scene

variable (s : Scene B b K)

structure Settle (bad : Finset Nat.Primes) : Prop extends s.Good where
  cov : Covers b K bad
  best : s.L.Best (tariff b bad s.δ)
  screen (p : bad) : ∃ C, 0 < C ∧ s.Screen (above K p) C

def localTotal : ℝ :=
  s.r ^ 2 / 2 * (b.m.energy * (ceiling b s.δ - density b * (logRD K * m2 s.f)))

def archTotal : ℝ :=
  (s.r ^ 2 * (cost b K * m2 s.f + chordCost b * s.δ) * density b) / 2

namespace Settle
variable {s} (gs : s.Settle bad)
include gs

lemma local_paid [PNT.PDiffLaws] [LocalContactSum] :
    (∑ p : bad, s.localCap (above K p)) ≤ s.localTotal := by
  change ∑ p ∈ bad.attach, s.localCap (above K p) ≤ s.localTotal
  rw [Finset.sum_attach bad (fun p => s.localCap (above K p))]
  simp only [localCap, p_above, ← Finset.mul_sum, localTotal]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ b.m.energy_nonneg)
    (by positivity)
  rw [← Finset.expect_sum_comm]
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, gs.cov.sum_diff]
  simp_rw [mul_sub]
  rw [Finset.expect_sub_distrib, ← Finset.expect_mul, gs.lineup.avg]
  exact sub_le_sub (gs.lineup.thrift bad _ gs.best gs.cov.toll) le_rfl

variable [Kit] [B.Regular] [B.R.Excess] [B.R.Ambient]

lemma plan :
    ∃ L : bad → Phi.Split K, Plan s.L.lane bad L ∧
      ∀ p : bad, 𝔼 k, s.reclaimed p (L p) k ≤ s.localCap (above K p) := by
  have loc (p : bad) : ∃ L : Phi.Split K, L.Good s.L.lane ∧ L.Narrow p ∧
      𝔼 k, s.reclaimed p L k ≤ s.localCap (above K p) := by
    obtain ⟨C, hp, h⟩ := gs.screen p
    simpa only [p_above] using h.exists_split gs.toGood hp
  choose L h1 h2 h3 using loc
  refine ⟨L, ⟨h1, h2, gs.cov.ram, ?_⟩, h3⟩
  intro p hp g h z z' hz hz'
  have lo := (gs.lineup.pulse.support (gs.lineup.occupied hz').2.1).1
  have hi := (gs.lineup.pulse.support (gs.lineup.occupied hz).2.1).2
  exact (sub_lt_self _ lo).trans_le (hi.trans (gs.cov.wide hp))

variable {hue : GField} (incl : hue ≤ K) (imag : ImagQuad hue)
include incl imag

lemma charge {L : bad → Phi.Split K} (hl : Plan s.L.lane bad L)
    (k) : s.price k s.f - s.price k 0 ≤
      s.archTotal + ∑ p : bad, s.reclaimed p (L p) k := by
  obtain ⟨c, hc⟩ := exists_sunset
  obtain ⟨_, flip⟩ := hc.flip imag incl
  have e : s.W.phi s.L.lane bad L (s.ticket k s.f) -
      s.W.phi s.L.lane bad L (s.ticket k 0) ≤ s.archTotal := by
    rw [gs.toGood.wheel.formula gs.toGood.shape hl (gs.toGood.tickets k) (hc.mirror _) flip,
      gs.toGood.wheel.formula gs.toGood.shape hl (gs.toGood.base k) (hc.mirror _) flip]
    exact gs.toGood.arch hc k
  unfold Wheel.phi at e
  unfold price reclaimed
  rw [Finset.sum_sub_distrib]
  linarith only [e]

lemma receipt [PNT.PDiffLaws] [LocalContactSum] :
    𝔼 k, (s.price k s.f - s.price k 0) ≤ s.archTotal + s.localTotal := by
  obtain ⟨L, hl, h⟩ := gs.plan
  have : Nonempty (Fin s.N) := Fin.pos_iff_nonempty.mp gs.num
  refine (Finset.expect_le_expect (fun k _ => gs.charge incl imag hl k)).trans ?_
  rw [Finset.expect_add_distrib, Fintype.expect_const, Finset.expect_sum_comm]
  exact add_le_add le_rfl ((Finset.sum_le_sum (fun p _ => h p)).trans gs.local_paid)

end Settle
end Scene

def billed (b : Glimmer D) (δ V : ℝ) :=
  ((archCost b * V + chordCost b * δ) * density b + b.m.energy * ceiling b δ) / 2

lemma billed_exact : billed b 0 1 = b.budget := by
  unfold billed ceiling rate density archCost Glimmer.budget Modulation.budget Pulse.archRate
  ring

lemma balanced (s : Scene B b K) :
    s.archTotal + s.localTotal = s.r ^ 2 * billed b s.δ (m2 s.f) := by
  unfold Scene.archTotal Scene.localTotal billed cost
  ring

lemma billed_slack (b : Glimmer D) {ε : ℝ} (he : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ V, |V - 1| ≤ δ → billed b δ V ≤ b.budget + ε := by
  have cont : Continuous (fun x : ℝ × ℝ => billed b x.1 x.2) := by
    unfold billed ceiling
    fun_prop
  have h0 : billed b 0 1 < b.budget + ε := by simpa [billed_exact] using he
  obtain ⟨δ, hp, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((cont.tendsto (0, 1)) (gt_mem_nhds h0))
  refine ⟨δ, hp, fun V hv => le_of_lt (h (a := (δ, V)) ?_)⟩
  simpa [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, abs_of_pos hp] using hv

end OAI.NumberTheory.Langlands.GaloisReciprocity.Ribbon

/-!
# Redeeming the Coupon
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Ribbon

open _root_.MeasureTheory ArithmeticIntersections Price Phi Probe Pressure
open scoped BigOperators NNReal

set_option autoImplicit false

variable {F : GField}
variable {K : GField} {D : Hub} {b : Glimmer D}
variable {B : Base} [B.R.Full]

open Filter



def mesh (T : ℝ) (N : ℕ) : Finset ℝ :=
  Finset.univ.image (fun k : Fin N => Annuli.Baseline.shift T N k)

lemma Scene.Settle.redeem [Kit] [LocalContactSum] [PNT.PDiffLaws]
    [B.Regular] [B.R.Excess] [B.R.Ambient]
    {s : Scene B b K} {bad} (gs : s.Settle bad)
    {mask hue : GField} (inc : mask ≤ F) (incl : hue ≤ F) (imag : ImagQuad hue)
    {n} (desc : b.Descends mask F n) (h : F ≤ K)
    {a : b.J → Profile F.G} (pat : b.Pattern a)
    (tag : Tagged s.P F)
    {ε} (hb : ∀ V, |V - 1| ≤ s.δ → billed b s.δ V ≤ b.budget + ε) :
    ∃ θ ∈ mesh s.T s.N, s.R ≤ θ ∧
      Glimmer.quote s.S a s.P s.r θ s.w s.f -
      Glimmer.quote s.S a s.P s.r θ s.w 0 ≤ s.r ^ 2 * (b.budget + ε) := by
  have : Nonempty (Fin s.N) := Fin.pos_iff_nonempty.mp gs.num
  obtain ⟨k, _, hk⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty
    (gs.receipt (incl.trans h) imag)
  refine ⟨s.θ k, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩,
    (gs.toGood.bounds k).1, ?_⟩
  simp_rw [gs.toGood.quote inc desc h pat tag]
  rw [balanced] at hk
  exact hk.trans (mul_le_mul_of_nonneg_left (hb _ gs.accurate.sq) (sq_nonneg _))

theorem redeem [Kit] [LocalContactSum] [PNT.PDiffLaws]
    (ex : ∀ R : Arith, R.Excess) : Coupon := by
  constructor
  intro _ D b valid n hn mask hue F desc inc incl imag a pat B _ _ _ S hs P basic tag bound ε he
  have := ex B.R
  obtain ⟨δ, hp, hδ⟩ := billed_slack b he
  filter_upwards [bound hp, eventually_accurate hp, eventually_gt_atTop 0]
    with R hR hacc hpos
  obtain ⟨η, hη, hm⟩ := hR n hn
  refine ⟨min R⁻¹ η, lt_min (inv_pos.mpr hpos) hη, ?_⟩
  intro f hf hf'
  have acc := hacc _ (min_le_left ..) hf
  have clip : Clip f R η :=
    { hf with approx := fun x => (hf.approx x).trans (min_le_right ..) }
  filter_upwards [hm, eventually_gt_atTop 0] with M hM hposM
  intro r hr
  have tagged : Tagged (P n M) F :=
    fun e => tag hposM (desc.tag (label_eq.mp e))
  obtain ⟨T, hT, hRT⟩ := ((hM F).and (eventually_ge_atTop R)).exists
  obtain ⟨N, hN, hnum⟩ := (hT.and (eventually_gt_atTop 0)).exists
  obtain ⟨K, h, loc⟩ := hN
  obtain ⟨bad, cov⟩ := exists_covers valid.good K
  obtain ⟨L, hL, best⟩ := Lineup.exists_lineup inc h desc valid.good pat
    (cont_tariff bad δ valid.good)
  let s (w) : Scene B b K := ⟨L, S, P n M, f, R, η, T, N, r, w, δ⟩

  have screen : ∀ᶠ w in atTop, ∀ p : bad, ∃ C, 0 < C ∧ (s w).Screen (above K p) C := by
    rw [eventually_all]
    intro p
    obtain ⟨C, hc, bill⟩ := loc (above K p)
    filter_upwards [eventually_ge_atTop (C * r)] with w hw
    exact ⟨C, hc, fun I _ => bill f clip r w hr hw I _ rfl⟩
  refine ⟨mesh T N, ?_⟩
  filter_upwards [screen, eventually_gt_atTop ((s 0).cap * ∑ g, (L.lane g).mass)]
    with w scr fit
  have gs : (s w).Good :=
    ⟨hL, hs, basic hposM, tagged.mono h, clip, hf', acc, hRT, hnum, hr, fit⟩
  have settled : (s w).Settle bad := ⟨gs, cov, best, scr⟩
  exact settled.redeem inc incl imag desc h pat tagged hδ

end OAI.NumberTheory.Langlands.GaloisReciprocity.Ribbon
