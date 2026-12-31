module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Glimmer.Canopy.Wired

import OAI.NumberTheory.Langlands.BlochKato.Resonance
import OAI.NumberTheory.Langlands.BlochKato.Script.Products

/-!
# Current

Lantern follows from a single-stage sticker continuity estimate.
The estimate is expressed here normalized on a ball.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Glimmer

open LinearAlgebra.Langlands.MatrixTape BlochKato
open scoped Classical

variable {D : Hub} (b : Glimmer D)

open ArithmeticIntersections Packet Mark Section Pressure Fam Descent

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {n : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C n B E r s)
open Lab EN

open ProbabilityTheory

variable {b W} [Annuli.Pricer] [HaveMarker] [BasicAPI] {S : Roll K}
  {H : W.Booth (C.surface S n)} {heat : Heat W.Ext}
  [Fintype (C.surface S n).Bad]

variable (b H heat) in
def sticker (x : (b.lamp C S n).ι → Score2 W.Ext) :=
  (H.cart heat).price (b.lamp C S n).d x 0

variable (b H heat) in
def amperes (k : ℕ) (p : Mark.Place (rep k (b.lab n))) (i : (b.lamp C S n).ι) : Score2 W.Ext :=
  (H.kit heat).temp p (((b.lamp C S n).t i).copies k)

variable (b H heat) in
structure Current : Prop where
  pay (k : ℕ) (p : Mark.Place (rep k (b.lab n))) :
    b.sticker H heat (b.amperes H heat k p) = b.lampPay H heat k
  zero : b.sticker H heat 0 = 0
  near (R : ℝ) {ε : ℝ} (hr : 0 ≤ R) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (x y : (b.lamp C S n).ι → Score2 W.Ext) a, 0 ≤ a →
      (∀ i, dist (x i) (y i) ≤ a * δ) → (∀ i, dist (y i) 0 ≤ a * R) →
      |b.sticker H heat x - b.sticker H heat y| ≤ a ^ 2 * ε

lemma Current.lantern [StabilizeAPI] [AxisAPI] [RRAPI] [OrdinaryAPI] [Scope.RoomAPI]
    (hc : b.Current H heat) (hb : b.Valid) (hk : (H.kit heat).Valid) (d : PosReal) :
    b.Lantern H heat d := by
  intro ε hε
  let v := Real.sqrt (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1)
  obtain ⟨δ,hδ,near⟩ := hc.near v (Real.sqrt_nonneg _) hε
  refine ⟨δ,hδ,?_⟩
  intro k p x a L f R h err θ ht
  have hs := repScale_pos d k
  have ha : 0 ≤ a := (inv_pos.mpr hs).le
  have amp i : b.amperes H heat k p i = dilate a (x i) := by
    have t : x i = (b.amperes H heat k p i).scale (repScale d k) :=
      waves_copy hk d p i
    rw [t,← Score2.dilate_eq,dilate_dilate _ ha hs.le]
    simp [a,hs.ne']
  refine ⟨h.knit hb hk ha ht, ?_⟩
  rw [← hc.pay k p,h.payout hb hk ha ht]
  change |b.sticker H heat _ - (b.sticker H heat (L.launder a) - b.sticker H heat 0)| ≤ a ^ 2 * ε
  rw [hc.zero,sub_zero,abs_sub_comm]
  refine near _ _ a ha (fun i => ?_) (fun i => ?_)
  · rw [amp,Canopy.launder,← Score2.dilate_eq,dist_dilate _ _ ha]
    exact mul_le_mul_of_nonneg_left (err i) ha
  · rw [amp,dist_dilate_zero _ ha]
    have t : dist (x i) 0 = v := by
      rw [← Real.sqrt_sq dist_nonneg,Score2.dist_eq,Score2.toScore_zero,
        Score.d2_zero_sq,Score.pair_self_eq_integral,h.law]
    exact le_of_eq (by rw [t])

open _root_.Filter _root_.Topology

omit [Annuli.Pricer] [HaveMarker] [BasicAPI] in
private lemma tiny (C R : ℝ) {ε} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ C * ((δ + R) * δ) ≤ ε := by
  have tend : Tendsto (fun δ => C * ((δ + R) * δ)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun δ => C * ((δ + R) * δ) := by fun_prop
    simpa using this.continuousWithinAt (s := Set.Ioi 0) (x := 0) |>.tendsto
  exact ((eventually_mem_nhdsWithin).and (tend.eventually (ge_mem_nhds he))).exists

lemma Valid.current [AxisAPI] [OrdinaryAPI] [RRAPI] [Scope.RoomAPI] [Kit.SiteAPI] [Kit.StageValueAPI]
    (hb : b.Valid) (hk : (H.kit heat).Valid) : b.Current H heat := by
  have := H.sound
  let d := (b.lamp C S n).d
  let Q := H.cart heat
  let m : Q.Meter := hk.meter
  have good := hb.lamp_good C S n
  have t : Tray d := good.tray
  constructor
  · intro k p
    have eq := hk.stageValue.price p (good.copies k) 0
    rw [hk.float_zero] at eq
    rw [lampPay, Script.Chart.script,Script.copies_chart good]
    exact eq.symm
  · have l := m.law t
    change Q.price d 0 0 = 0
    have e : Q.point d 0 0 = 0 := by funext j; cases j <;> rfl
    rw [Cart.price,e,l.pay_hit l.hit_zero,Board.raw,(Paste.refl l.split _).eq]
    change H.F.free.chi.toReal = 0
    simp [H.F.ax.chi_free]
  · intro R ε hr he
    obtain ⟨δ,hδ,h⟩ := tiny (Q.board d).loud R he
    refine ⟨δ,hδ,fun x y a ha close small => ?_⟩
    have z := Rich.zero m.affine
    have u := mul_nonneg ha hr
    have v := mul_nonneg ha hδ.le
    apply (m.resonance t z z u v small
      (fun _ => by simpa using u) close (fun _ => by simpa using v)).trans
    apply le_trans ?_ (mul_le_mul_of_nonneg_left h (sq_nonneg a))
    exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Glimmer
