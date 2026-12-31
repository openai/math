module

public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Placard
public import OAI.CategoryTheory.Langlands.ReductionTail
import OAI.CategoryTheory.Langlands.GenRedGap

/-!
# Gifts at a bank of widths

Receipts specialized at arbitrary widths. The upper clause at FG
implies it for every choice of widths. Conversely the upper clause
for widths tending to infinity implies it at FG. From now on widths
need only be eventually positive (and need not tend to infinity
except where indicated).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Almanac

open CategoryTheory.Langlands

open Anchor Filter
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}
variable [GenericKit.{0}] {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {b : Banner l a} {I : Type}
variable {T : I → Terrain l (fun _ => a)} {s : I → Shipment}

section
variable (o T s)

abbrev widthTariff (U : UFrame I) (W : I → ℝ) :
    Tariff U (fun i => Sb (win (W i) (o.bundle S (s i).w))) where
  fee i := (T i).unit B.gears (s i).w * max (W i) 0
  nonneg := Eventually.of_forall fun _ => mul_nonneg (Terrain.unit_pos ..).le (le_max_right ..)
  base _ := by simp

end

variable {U : UFrame I} {W : I → ℝ}

namespace Placard
variable (P : Placard o b T s) (U) (W)

def saleW (d) (i) := genRed (W i) (P.sale d i)

def couponW (d) := (widthTariff o T s U W).val (P.saleW W d)

def giftW (Ω : Plaque S) :=
  store (fun d : {d // Banner.Plaint.Good d U Ω} => P.couponW U W d.val)

def EarnsW (Ω : Plaque S) (x) :=
  (widthTariff o T s U W).Tracks x (P.giftW U W Ω)


lemma exists_earnsW (Ω : Plaque S) : ∃ x, P.EarnsW U W Ω x :=
  ⟨_,(widthTariff o T s U W).tracks_rep _⟩

def Deploys (μ : ℝ) (W : I → ℝ) :=
  ∀ Ω, (widthTariff o T s U W).Upper
    (fun d : {d // Banner.Plaint.Good d U Ω} => P.saleW W d.val)
    (budget μ Ω)

end Placard

section
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {A : FB C} {D : Type*} (q : D → Sb (gen C A)) (R : Finset D)

private lemma rank_red_span_le {w : ℝ} (hw : 0 < w) :
    rk (R.sup (fun d => genRed w (q d))) / w ≤ rk (R.sup q) := by
  rw [div_le_iff₀' hw]
  conv_rhs => rw [← max_eq_left hw.le]
  rw [← rk_genRed]
  exact rk_mono (Finset.sup_le fun _ hd => genRed_mono _ (Finset.le_sup hd))

theorem tendsto_rank_red_span :
    Tendsto (fun w => rk (R.sup fun d => genRed w (q d)) / w) atTop (𝓝 (rk (R.sup q))) := by
  classical
  induction R using Finset.induction with
  | empty => simp
  | @insert d R _ ih =>
    have h := (tendsto_gap_genRed (q d) (R.sup q)).add ih
    rw [gap_eq (q d), sub_add_cancel, ← Finset.sup_insert] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_
      ((eventually_gt_atTop 0).mono fun _ hw => rank_red_span_le q _ hw)
    filter_upwards [eventually_gt_atTop 0] with w hw
    rw [Finset.sup_insert, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hw.le
    rw [← le_sub_iff_add_le, ← gap_eq]
    exact gap_anti_right (Finset.sup_le fun _ he => genRed_mono _ (Finset.le_sup he)) _

end

namespace Placard

variable {P : Placard o b T s} {μ : ℝ}

theorem Invests.deploys (h : P.Invests U μ) (hW : ∀ᶠ i in U.f, 0 < W i) : P.Deploys U μ W := by
  intro Ω R ε e
  filter_upwards [hW,h Ω R ε e] with i hi hr
  apply le_trans _ hr
  change _ / ((T i).unit B.gears (s i).w * max (W i) 0) ≤ _
  rw [max_eq_left hi.le,mul_comm,← div_div]
  exact div_le_div_of_nonneg_right (rank_red_span_le _ _ hi) (Terrain.unit_pos ..).le

theorem invests_iff [U.CI] :
    P.Invests U μ ↔ ∀ W, Tendsto W U.f atTop → P.Deploys U μ W := by
  refine ⟨fun h _ t => h.deploys (t.eventually (eventually_gt_atTop 0)),fun h Ω R ε e => ?_⟩
  obtain ⟨n,hn⟩ := UFrame.CI.exists_tendsto U
  let D := {d : b.Plaint (venues T) // d.Good U Ω}
  let q (i : I) (d : D) := P.sale d.val i
  let u (i : I) := (T i).unit B.gears (s i).w
  have aux (i : I) :
      ∃ w : ℝ, n i < w ∧ rk (R.sup (q i)) / u i ≤
        rk (R.sup fun d => genRed w (q i d)) / (u i * max w 0) + ε/2 := by
    have t := (tendsto_rank_red_span (q i) R).div_const (u i)

    obtain ⟨w,w₁,w₂⟩ := ((eventually_gt_atTop (n i : ℝ)).and (t.eventually
      (le_mem_nhds (sub_lt_self _ (half_pos e))))).exists
    refine ⟨w,w₁,?_⟩
    rw [max_eq_left ((Nat.cast_nonneg _).trans w₁.le),mul_comm, ← div_div]
    exact (sub_le_iff_le_add).mp w₂
  choose W w₁ w₂ using aux
  have tW := tendsto_atTop_mono (fun i => (w₁ i).le) (tendsto_natCast_atTop_atTop.comp hn)
  filter_upwards [h W tW Ω R _ (half_pos e)] with i hi
  exact (w₂ i).trans ((add_le_add_left hi _).trans (by rw [add_assoc,add_halves]))

namespace Deploys
variable (h : P.Deploys U μ W) {Ω : Plaque S} {d : b.Plaint (venues T)}
include h

lemma tracks (g : d.Good U Ω) :
    (widthTariff o T s U W).Tracks (P.saleW W d) (P.couponW U W d) :=
  ((h Ω).paid ⟨_,g⟩).tracks

variable [U.CI]

lemma upper (g : d.Good U Ω) : P.couponW U W d ≤ P.giftW U W Ω :=
  (h Ω).stores.upper ⟨_,g⟩

lemma bound (Ω : Plaque S) : rk (P.giftW U W Ω) ≤ budget μ Ω :=
  (h Ω).stores.bound

lemma least {k} (hk : ∀ d, Banner.Plaint.Good d U Ω → P.couponW U W d ≤ k) :
    P.giftW U W Ω ≤ k :=
  (h Ω).stores.least fun d => hk _ d.property

lemma mono : Monotone (P.giftW U W) :=
  fun _ _ e => h.least fun _ g => h.upper (g.mono e)

end Deploys
end Placard

/-! ## Reduction of paid cuts -/

section


def reduceRaw (W : I → ℝ) (x : ∀ i, o.Cuts S (s i).w) :=
  fun i => genRed (W i) (x i)

def reduce (W : I → ℝ) (k : (actualTariff o T s U).Space) :=
  (widthTariff o T s U W).val (reduceRaw W ((actualTariff o T s U).rep k))

variable (hW : ∀ᶠ i in U.f, 0 < W i)
  {x y : ∀ i, o.Cuts S (s i).w} {k j : (actualTariff o T s U).Space}
include hW

private lemma reduce_rk_event (x : ∀ i, o.Cuts S (s i).w) :
    ∀ᶠ i in U.f, rk (reduceRaw W x i) / (widthTariff o T s U W).fee i =
      rk (x i) / (actualTariff o T s U).fee i := by
  filter_upwards [hW] with i e
  change rk (genRed _ _) / ((T i).unit B.gears (s i).w * max (W i) 0) = _
  rw [rk_genRed,max_eq_left e.le,mul_comm _ (W i),mul_div_mul_left _ _ e.ne']

lemma reduce_paid (hx : (actualTariff o T s U).Paid x) :
    (widthTariff o T s U W).Paid (reduceRaw W x) := by
  obtain ⟨c,h⟩ := hx
  refine ⟨c, ?_⟩
  filter_upwards [h,reduce_rk_event (T:=T) hW x] with i hi e using e.trans_le hi

private lemma reduce_order (hx : (actualTariff o T s U).Tracks x k)
    (hy : (actualTariff o T s U).Tracks y j) (e : k ≤ j) :
    (widthTariff o T s U W).val (reduceRaw W x) ≤ (widthTariff o T s U W).val (reduceRaw W y) := by
  rw [((reduce_paid hW hx.1).tracks.le_iff (reduce_paid hW hy.1).tracks)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((hx.le_iff hy).mp e)
    ((widthTariff o T s U W).nonneg.mono fun _ hi => div_nonneg (gap_nonneg ..) hi) ?_
  filter_upwards [hW] with i hi
  apply le_trans (div_le_div_of_nonneg_right ((genRedMono (W i) _).gap_le (x i) (y i))
    (mul_nonneg (Terrain.unit_pos ..).le (le_max_right ..)))
  change max (W i) 0 * _ / ((actualTariff o T s U).fee i * max (W i) 0) ≤ _
  rw [max_eq_left hi.le,mul_comm _ (W i),mul_div_mul_left _ _ hi.ne']

lemma reduce_mono :
    Monotone (reduce W : (actualTariff o T s U).Space → (widthTariff o T s U W).Space) :=
  fun _ _ => reduce_order hW ((actualTariff o T s U).tracks_rep _)
    ((actualTariff o T s U).tracks_rep _)

lemma reduce_tracks (hx : (actualTariff o T s U).Tracks x k) :
    (widthTariff o T s U W).Tracks (reduceRaw W x) (reduce W k) :=
  ⟨reduce_paid hW hx.1,
    le_antisymm (reduce_order hW hx ((actualTariff o T s U).tracks_rep _) le_rfl)
      (reduce_order hW ((actualTariff o T s U).tracks_rep _) hx le_rfl)⟩

lemma rk_reduce (k : (actualTariff o T s U).Space) : rk (reduce W k) = rk k :=
  tendsto_nhds_unique ((reduce_tracks hW ((actualTariff o T s U).tracks_rep k)).tendsto_rk.congr'
    (reduce_rk_event hW _))
    ((actualTariff o T s U).tracks_rep k).tendsto_rk

end

lemma Placard.Invests.giftW_le [U.CI] {P : Placard o b T s} {μ} (h : P.Invests U μ)
    (hW : ∀ᶠ i in U.f, 0 < W i) (Ω) :
    P.giftW U W Ω ≤ reduce W (P.gift U Ω) := by
  refine (h.deploys hW).least fun d g => le_trans ?_ (reduce_mono hW (h.upper g))
  exact (reduce_tracks hW (h.tracks g)).2.le

end OAI.NumberTheory.Langlands.LatticeModifications.Almanac
