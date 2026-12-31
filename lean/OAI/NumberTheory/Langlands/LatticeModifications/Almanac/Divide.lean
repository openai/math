module

public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.FareMono
public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Mosaic
import OAI.CategoryTheory.Langlands.GenRedGap

/-!
# Splitting gifts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Almanac

open CategoryTheory.Langlands
open Anchor Filter _root_.Topology
open scoped Ac
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}
variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {b : Banner l a} {I : Type}
variable {T : I → Terrain l (fun _ => a)} {s : I → Shipment}
variable {t : Terrain l (fun _ => a)}

variable {P : Placard o b T s} {U : UFrame I} {W : I → ℝ} {r : Route I}
    {μ : ℝ} {Ω : Plaque S} {d : b.Plaint (venues T)}

namespace Placard

/-- Redirect calculations on a vector of sales. -/
lemma Registered.redirect_aux (h : P.Registered U r t) {i}
    (eq : r.shipment i = s i)
    (op : ∀ w, (b.Plaint (venues T) → o.Cuts S w) → ℝ) :
    op (s i).w (fun d => P.sale d i) =
      op (r.shipment i).w (fun d => (P.printer r t).sale h.part d i) := by
  calc
    _ = op (r.shipment i).w (fun d => redirect o S _ (P.sale d i)) := by
      rw [eq]
      simp only [redirect,changeWord_self]
    _ = _ := congrArg _ (funext fun d =>
      (P.receipt_eq (t := t) r h.part eq d.port d.q d.c).symm)

private def Shatters (P : Placard o b T s) (U : UFrame I) : Prop :=
  ∀ (W : I → ℝ), Thick U W → ∀ d, Banner.Plaint.Valid d U →
  ∀ (x : Finpartition d.port.U) (y : Finpartition d.port.V),
  Tendsto (fun i => gap (P.saleW W d i)
      (x.parts.sup fun u => y.parts.sup fun w => P.saleW W (d.cell u w) i) /
    (widthTariff o T s U W).fee i) U.f (𝓝 0)

private lemma shatters_registered (h : P.Registered U r t) (shine : Shine o) :
    P.Shatters U := by
  obtain ⟨_,⟨_⟩⟩ := shine
  have := h.ci
  have voc : (stage o I).Vocally :=
    fun _ => ⟨⟨_,_,_,_,o.vocal⟩,rfl⟩
  intro W hw d hd x y
  refine (h.issues.mosaic h.part voc hd x y hw).congr' ?_
  filter_upwards [h.route, hw.pos] with i eq pos
  congr 1
  · exact (h.redirect_aux eq fun _ a => gap (genRed (W i) (a d))
      (x.parts.sup fun u => y.parts.sup fun w => genRed (W i) (a (d.cell u w)))).symm
  · change (r.cap o T t r.A).unit i * _ = _ * max _ _
    rw [r.cap_unit, max_eq_left pos.le, ← eq]

private lemma shatters (shine : Shine o) (a : Across U (fun V => ∃ r t, P.Registered V r t)) :
    P.Shatters U := by
  obtain ⟨J,L,e,av,ae⟩ := a
  intro W hw d hd x y
  obtain ⟨c,p,w⟩ := hw
  refine av.tendsto ?_
  filter_upwards [ae,av.valid hd,av.mp w] with j h hd w
  obtain ⟨r,t,h⟩ := h
  exact shatters_registered h shine W ⟨c,p,w⟩ d hd x y

variable [U.CI]

omit [VelocityKit] [Serre.Available] [U.CI] in
private lemma shatter_one (h : P.Shatters U) (hw : Thick U W) (k : P.Deploys U μ W)
    (hd : d.Good U Ω)
    (x : Finpartition d.port.U) (y : Finpartition d.port.V) :
    P.couponW U W d ≤ x.parts.sup fun u => y.parts.sup fun w => P.couponW U W (d.cell u w) := by
  let a u w := P.saleW W (d.cell u w)
  let z u w := P.couponW U W (d.cell u w)
  have ht : (widthTariff o T s U W).Tracks
      (fun i => x.parts.sup fun u => y.parts.sup fun w => a u w i)
      (x.parts.sup fun u => y.parts.sup fun w => z u w) :=
    Tariff.Tracks.finset_sup (p := fun u i => y.parts.sup fun w => a u w i) fun u hu =>
      Tariff.Tracks.finset_sup (p := a u) fun w hw =>
        k.tracks (d := d.cell u w) (hd.sub ⟨rfl,x.le hu,y.le hw⟩)
  exact ((k.tracks hd).le_iff ht).mpr (h W hw d hd.toValid x y)

lemma splitW (shine : Shine o)
    (a : Across U (fun V => ∃ r t, P.Registered V r t))
    (h : P.Invests U μ) (hw : Thick U W) :
    Mask.Split (P.giftW U W) (budget μ) := by
  have k := h.deploys hw.pos
  refine ⟨k.mono,fun Ω π =>
    le_antisymm (Finset.sup_le fun _ hc => k.mono (π.le hc))
      (k.least ?_), k.bound⟩
  intro d hd
  apply gap_nonpos.mp
  apply le_of_forall_pos_le_add
  intro ε pos
  rw [zero_add]
  let g := P.giftW U W
  let C := max μ 1
  have hp : 0 < C := one_pos.trans_le (le_max_right ..)
  obtain ⟨B,small,cov⟩ := collar π (div_pos pos hp)
  obtain ⟨x,y,m⟩ := Portico.mosaic (use := fun c => c ∈ π.parts ∨ c = B) hd.inside cov
  let G := π.parts.sup g
  have le : P.couponW U W d ≤ G ⊔ g B := by
    refine (shatter_one (shatters shine a) hw k hd x y).trans
      (Finset.sup_le fun u hu => Finset.sup_le fun w hw => ?_)
    obtain ⟨c,hc,i⟩ := m u hu w hw
    have good : (d.cell u w).Good U c :=
      ⟨hd.toValid.sub ⟨rfl,x.le hu,y.le hw⟩,i⟩
    refine (k.upper good).trans ?_
    rcases hc with hc|rfl
    · exact le_sup_of_le_left (Finset.le_sup hc)
    · exact le_sup_right
  calc
    _ ≤ gap (G ⊔ g B) G := gap_mono_left le _
    _ = gap (g B) G := by rw [gap_eq,sup_comm G, sup_assoc, sup_idem, gap_eq]
    _ ≤ rk (g B) := by
      have h' := rk_mono (show ⊥ ≤ g B ⊓ G from bot_le)
      rw [Tariff.space_base] at h'
      exact sub_le_self _ h'
    _ ≤ μ * area B := k.bound B
    _ ≤ C * area B :=
      mul_le_mul_of_nonneg_right (le_max_left ..) MeasureTheory.measureReal_nonneg
    _ ≤ ε := ((lt_div_iff₀' hp).mp small).le

end Placard

omit [VelocityKit] [Serre.Available] in
lemma le_of_reduce {k l : (actualTariff o T s U).Space}
    (le : ∀ W, Thick U W → reduce W k ≤ reduce W l) : k ≤ l := by
  let x := (actualTariff o T s U).rep k
  let y := (actualTariff o T s U).rep l
  let q := (actualTariff o T s U).fee
  have hx := Tariff.tracks_rep _ k
  have hy := Tariff.tracks_rep _ l
  apply gap_nonpos.mp
  apply le_of_forall_pos_le_add
  intro ε pos
  have find (i : I) : ∃ w : ℝ, 1 ≤ w ∧
      gap (x i) (y i) / q i ≤
       gap (genRed w (x i)) (genRed w (y i)) / (q i * max w 0) + ε := by
    have lim := (tendsto_gap_genRed (x i) (y i)).div_const (q i)
    obtain ⟨w,h,g⟩ := ((eventually_ge_atTop 1).and
      (lim.eventually (le_mem_nhds (sub_lt_self _ pos)))).exists
    refine ⟨w,h,?_⟩
    rw [max_eq_left (zero_le_one.trans h),mul_comm,← div_div]
    exact sub_le_iff_le_add.mp g
  choose W h g using find
  have hw : Thick U W := ⟨1,one_pos, Eventually.of_forall h⟩
  exact le_of_tendsto_of_tendsto (hx.tendsto_gap hy)
    ((((reduce_tracks hw.pos hx).le_iff (reduce_tracks hw.pos hy)).mp
      (le W hw)).add_const ε)
    (Eventually.of_forall g)

namespace Placard

omit [VelocityKit] [Serre.Available] in
lemma reduce_coupon (h : P.Invests U μ) (hw : ∀ᶠ i in U.f, 0 < W i) (hd : d.Good U Ω) :
    reduce W (P.coupon U d) = P.couponW U W d :=
  (reduce_tracks hw (h.tracks hd)).2.symm

lemma split [U.CI] (shine : Shine o)
    (a : Across U (fun V => ∃ r t, P.Registered V r t))
    (h : P.Invests U μ) :
    Mask.Split (P.gift U) (budget μ) := by
  refine ⟨h.mono,fun Ω π =>
    le_antisymm (Finset.sup_le fun _ hc => h.mono (π.le hc)) (h.least ?_), h.bound⟩
  intro d hd
  refine le_of_reduce fun W hw => ?_
  rw [reduce_coupon h hw.pos hd]
  refine ((h.deploys hw.pos).upper hd).trans ?_
  rw [← (splitW shine a h hw).split Ω π]
  exact Finset.sup_le fun c hc =>
    (h.giftW_le hw.pos c).trans (reduce_mono hw.pos (Finset.le_sup hc))

end Placard
end OAI.NumberTheory.Langlands.LatticeModifications.Almanac
