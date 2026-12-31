module

public import OAI.NumberTheory.Langlands.LatticeModifications.MapHinge
import OAI.Combinatorics.Langlands.GapSup
import OAI.NumberTheory.Langlands.Jordan.Subdivision
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology

/-!
# Trimming the rim

To guard a plaque by stalls inside that same plaque we must trim
its boundary; the roof bounds the cost of the rim by sigma times area times
a uniform constant since the contact forecast uses polar vectors
in a bounded set.

Also price-trimming: the clipped reel at depth c*t reads the
increment in pressure from j-c to j; thus we can lower bound by
the forecast increment minus the deficit in the full-pressure bound.


-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type}

open Set

namespace Anchor
open Filter
variable {a : S.QuakeShape}

open _root_.MeasureTheory

lemma area_nonneg (Ω : Plaque S) : 0 ≤ area Ω := measureReal_nonneg


lemma trim (Ω : Plaque S) {ε : ℝ} (hε : 0 < ε) :
    ∃ W : Plaque S, W ≤ Ω ∧
      closure (W : Set (Offset S.n F)) ⊆ interior (Ω : Set (Offset S.n F)) ∧
      area (Ω \ W) < ε := by
  let μ := Offset.Haar S.n F S.b
  let E : Set (Offset S.n F) := Ω
  have ht : μ (interior E) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono interior_subset) Ω.isJordan.measure_lt_top).ne
  have : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  obtain ⟨Z,Zin,cZ,z⟩ := isOpen_interior.measurableSet.exists_isCompact_sdiff_lt ht
    (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨W,-,sub,inc⟩ := Jordan.exists_between μ cZ isOpen_interior Zin
  refine ⟨W,fun _ hw => interior_subset (inc (subset_closure hw)),inc,?_⟩
  have inc' : E \ W ⊆ (interior E \ Z) ∪ frontier E := by
    rintro x ⟨hx,n⟩
    by_cases m : x ∈ interior E
    · exact .inl ⟨m, fun g => n (sub g)⟩
    · exact .inr ⟨subset_closure hx,m⟩
  change (μ (E \ W)).toReal < ε
  have q := (measure_mono (μ := μ) inc').trans (measure_union_le ..)
  rw [show μ (frontier E) = 0 from Ω.isJordan.null,add_zero] at q
  exact ENNReal.toReal_lt_of_lt_ofReal (q.trans_lt z)

private lemma contact_cont (w : S.clock.Panel → ℝ) (j : ℝ) :
    Continuous (fun x => S.clock.contact w (S.clock.signed (S.clock.span x)) j) := by
  classical
  have h : Continuous (fun x : _ → ℝ => S.clock.signed (S.clock.span x)) :=
    (S.clock.signed (R := ℝ)).continuous_of_finiteDimensional.comp
      (S.clock.span (R := ℝ)).continuous_of_finiteDimensional
  unfold ClockData.contact ClockData.contactRed ClockData.ctCoeff ClockData.ctPanel
  refine continuous_const.mul (continuous_finsetSum _ (fun u _ =>
    continuous_const.mul (continuous_const.mul (continuous_finsetProd _ (fun i _ =>
      (continuous_const.mul (((continuous_apply i).comp h).pow _ |>.div_const _)).mul
        continuous_const)))))


variable {b : Banner l a} {K : Set S.clock.Color} {R : ℝ}

lemma Banner.Open.bound (hb : b.Open K) (j M : ℝ) :
    ∃ B > 0, ∀ {I} (e : Episode I l a), e.Booked b K M → e.fore b j ≤ B := by
  obtain ⟨N,hN⟩ := hb.compact.bddAbove_image S.clock.continuous_len.norm.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_closedBall 0 (M * |N|)).bddAbove_image
    (contact_cont b.w j).continuousOn
  refine ⟨max 1 B,one_pos.trans_le (le_max_left ..),fun e book => ?_⟩
  have bd : e.polar ∈ Metric.closedBall 0 (M * |N|) := by
    rw [Metric.mem_closedBall, dist_zero_right,
      show e.polar = ∑ d ∈ e.A, (e.r.x d).width • S.clock.len (e.r.s0.color d.col) by
        ext; simp [Episode.polar]]
    apply (norm_sum_le ..).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right book.total (abs_nonneg N))
    rw [Episode.total, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro d hd
    have nn : 0 ≤ (e.r.x d).width := (e.r.x d).width_pos.le
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg nn]
    exact mul_le_mul_of_nonneg_left ((hN ⟨_,book.color d hd,rfl⟩).trans (le_abs_self N)) nn
  exact (hB ⟨_,bd,rfl⟩).trans (le_max_right ..)


variable [GenericKit.{0}] [Serre.Available.{0}]
  {L : LabelKit} {A : RateAtlas L}
variable {f : Fleet A p} {j c t : ℝ}
namespace Episode

variable {e : Episode I l a}
  {T : f.Round I} {h : T.Valid e.r e.U e.A}
  {P : e.press T b} {v : Viewport e.U}


abbrev bill (e : Episode I l a) (T : f.Round I) (h : T.Valid e.r e.U e.A)
    (v : Viewport e.U) (b : Banner l a) (t : ℝ) (Ω : Plaque S) (j : ℝ) :=
  (e.c T).reel h v (e.r.Home e.U e.A) b.x b.z b.w t Ω (j*t)

abbrev HasBill (e : Episode I l a) (T : f.Round I) (h : T.Valid e.r e.U e.A)
    (v : Viewport e.U) (b : Banner l a) (t : ℝ) (Ω : Plaque S) (j : ℝ) :=
  (e.c T).HasReel h v (e.r.Home e.U e.A) b.x b.z b.w t Ω (j*t)

namespace Cap

variable (s : e.Cap b (T.stage S) h)
include s

private lemma int {x : ℝ} (hx : 0 ≤ x) (xj : x ≤ j) (hj : j ≤ b.j) :
    IntervalIntegrable (e.fore b) volume x j :=
  (s.mono.mono (by rw [uIcc_of_le xj]; exact Icc_subset_Icc hx hj)).intervalIntegrable

variable (hv : ∀ i, v.width i = 1)
    (hj : j ∈ Ioo 0 b.j) (ht : 0 < t)
    {Ω : Plaque S}
    (g : e.HasBill T h v b t Ω j)
include hv hj ht g


lemma paid_le : rk (e.bill T h v b t Ω j) ≤ e.expect b Ω j t :=
  s.bound _ hv hj ht Ω g

lemma bill_bound {B : ℝ} (bd : e.fore b j ≤ B) :
    rk (e.bill T h v b t Ω j) ≤ e.sigma * (area Ω * (t * (j * B))) := by
  apply (s.paid_le hv hj ht g).trans
  simp only [expect, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ e.sigma_pos.le
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ ht.le) (area_nonneg _)
  have w := intervalIntegral.integral_mono_on hj.1.le
    (s.int le_rfl hj.1.le hj.2.le) (g := fun _ => B) intervalIntegrable_const
    (fun _ hx => (s.mono ⟨hx.1, hx.2.trans hj.2.le⟩ ⟨hj.1.le,hj.2.le⟩ hx.2).trans bd)
  simpa [intervalIntegral.integral_const] using w

lemma increment (hc : 0 < c) (cj : c < j) :
    c*t * (e.sigma * area Ω * e.fore b (j-c)) ≤
      clip (e.bill T h v b t Ω j) ⊥ (c*t) +
        (e.expect b Ω j t - rk (e.bill T h v b t Ω j)) := by
  have pos := sub_pos.mpr cj
  have lt := sub_lt_self j hc
  have lj : j-c ∈ Ioo 0 b.j := ⟨pos,lt.trans hj.2⟩
  have qr := s.paid_le hv lj ht (g.down (mul_le_mul_of_nonneg_right lt.le ht.le))
  have eq : lower (c*t) (e.bill T h v b t Ω j) = e.bill T h v b t Ω (j-c) := by
    unfold bill
    rw [g.lower_reel (mul_pos hc ht).le, sub_mul]
  rw [clip,eq]
  simp only [gap, inf_bot_eq]
  suffices incr : c*t * (e.sigma * area Ω * e.fore b (j-c)) ≤
      e.expect b Ω j t - e.expect b Ω (j-c) t by linarith only [qr,incr]
  unfold expect
  have i := s.int pos.le lt.le hj.2.le
  rw [← mul_sub, ← intervalIntegral.integral_add_adjacent_intervals
    (s.int le_rfl pos.le lj.2.le) i, add_sub_cancel_left]
  have m := intervalIntegral.integral_mono_on lt.le
    (f := fun _ => e.fore b (j-c)) intervalIntegrable_const i
    (fun _ hx => s.mono ⟨pos.le,lj.2.le⟩ ⟨pos.le.trans hx.1, hx.2.trans hj.2.le⟩ hx.1)
  rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul] at m
  apply le_trans _ (mul_le_mul_of_nonneg_left m
    (mul_nonneg (mul_nonneg e.sigma_pos.le (area_nonneg _)) ht.le))
  exact le_of_eq (by ring)

end Cap
end Episode

namespace Episode

open Combinatorics.Langlands

lemma rim {e : Episode I l a}
  {T : f.Round I} {h : T.Valid e.r e.U e.A}
    {v : Viewport e.U} {W Ω : Plaque S}
    (core : e.HasBill T h v b t W j) (sub : W ≤ Ω)
    (edge : e.HasBill T h v b t (Ω \ W) j) (G) :
    gap (e.bill T h v b t Ω j) G ≤
      gap (e.bill T h v b t W j) G + rk (e.bill T h v b t (Ω \ W) j) := by
  have eq : (W : Set (Offset S.n F)) ∪ ((Ω \ W : Plaque S) : Set (Offset S.n F)) = Ω :=
    union_sdiff_cancel sub
  have un : e.bill T h v b t Ω j =
      e.bill T h v b t W j ⊔ e.bill T h v b t (Ω \ W) j := by
    have l := core.reel_union edge
    rw [eq] at l
    exact l
  rw [un]
  apply (gap_sup₂_left ..).trans
  refine add_le_add le_rfl ((gap_anti_right bot_le _).trans ?_)
  simp [gap]

end Episode

namespace Rope

variable [HaveLocale] [VelocityKit.{0}]
  {M : ℝ} {Ω : Plaque S} {n : Bower l a} {m : Mode n}

theorem approximate (r : Rope f b K M j t Ω m)
    (G : Finset (Subgroup l.J)) (hG : ∀ K ∈ G, IsCompact (K : Set l.J))
    (hf : f.Rigorous) (eq : b.root = n.ref)
    (hb : b.Open K) (hj : j ∈ Ioo 0 b.j) (ht : 0 < t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : Card b m Ω, k.Spacious G ∧ ∀ {I} (e : Episode I l a)
      (book : e.Booked b K M), b.Timed m k.H e.U e.r.v →
      ∀ {v : Viewport e.U}, (∀ i, v.width i = 1) →
      ∀ {ι} [Fintype ι] {s : ι → b.Stall e.r.v}, k.Play e.U s →
      ∀ (T : f.Round I) [∀ i, Subsingleton (Eval (T.C i))]
        (h : T.Valid e.r e.U e.A), e.Cap b (T.stage S) h →
        ∀ {P : e.press T b}, P.Offers e.U →
        e.HasBill T h v b t Ω j ∧
        gap (e.bill T h v b t Ω j)
          (e.pile T v r.w fun i => P.sale book.part (k.plaint s i)) ≤ e.sigma * ε := by
  obtain ⟨B,hB,bound⟩ := hb.bound j M
  have d := mul_pos ht (mul_pos hj.1 hB)
  obtain ⟨W,sub,fine,small⟩ := trim Ω (div_pos (half_pos hε) d)
  have jt := (mul_pos hj.1 ht).le
  obtain ⟨k,rm,hk,g⟩ := r.hinge G hG hf eq jt (half_pos hε) sub fine
  refine ⟨k,rm,?_⟩
  intro I e book tim v hv ι _ s play T _ h cap P issues
  obtain ⟨core,err⟩ := g e book tim hv play T h issues
  rw [hk] at tim
  refine ⟨r.hasReel hf eq jt book tim hv issues le_rfl, ?_⟩
  have edge : e.HasBill T h v b t (Ω \ W) j :=
    r.hasReel hf eq jt book tim hv issues sdiff_le
  apply (Episode.rim core sub edge _).trans
  exact (add_le_add err ((cap.bill_bound hv hj ht edge (bound e book)).trans
    (mul_le_mul_of_nonneg_left ((lt_div_iff₀ d).mp small).le e.sigma_pos.le))).trans_eq
      (by rw [← mul_add, add_halves])

end Rope
end Anchor
end OAI.NumberTheory.Langlands.LatticeModifications
