module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Career.Show
import OAI.Combinatorics.Langlands.GapSup

/-!
# Rectangular diagnostics on positive packets

Supplement for 5/vertical, vert:intersection. At high actual engaging
packets, the kernel consists exactly of subobjects satisfying **all**
rectangle tests on this mask; any rich subfamily in fact suffices.
Each test uses pullback to raw currency and the *width* coupon there;
richness uses the era tariff rank of finite spans of those widths
(rectangles in a cell share input). This describes a direct intersection,
rather than a limit formula across refinements for the specialization from
the generic-fiber receipt.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo


open Anchor Almanac Filter
open scoped _root_.Topology

namespace Actual.Films

open Combinatorics.Langlands

variable {F : Type} [Field F] [NumberField F]
    {B : Backdrop} {S : FieldSetup F} {g : Foundry B S} {s : g.Shop}
    [GenericKit.{0}] {o : Outpost B} {I : Type}
    {z : Actual s o I} {W : I → ℝ} {l : S.Scope o.p}
    {a : S.QuakeShape} {b : Banner l a}
    {T : I → Terrain l (fun _ => a)} {x y : I → Sigils}
    {U : UFrame I}


variable (U) (P : Placard o b T (z.parcels x y)) (W)

def ListRich (μ : ℝ) (Ω : Plaque S) (R : Set (b.Plaint (venues T))) : Prop :=
  ∀ ε > 0, ∃ (q : Finpartition Ω)
    (J : ∀ c : Plaque S, Finset {d : b.Plaint (venues T) // d.Good U c}),
    (∀ c ∈ q.parts, ∀ d ∈ J c, d.val ∈ R) ∧
    ∑ c ∈ q.parts, (budget μ c -
      rk ((J c).sup fun d => P.couponW U W d.val)) < ε

variable {W} [Serre.Available.{0}]

/-- At a raw plate. Pull the year probe back; it is inside the plate up to
zero asymptotic gap. -/
def Within (f : z.Films W) (p : z.Domain) (d : b.Plaint (venues T)) : Prop :=
  Tendsto (fun i => (f i).camera.miss (p i) (P.saleW W d i)) U.f (𝓝 0)

variable {U P} {f : z.Films W} {μ m : ℝ} {k : Plaque S → (z.table U).Result}


omit [Serre.Available] in
theorem listRich_all [U.CI] (r : P.Redeemed U μ)
    (high : Tendsto W U.f atTop) (Ω : Plaque S) :
    ListRich W U P μ Ω {d | d.Good U Ω} := by
  classical
  intro ε e
  obtain ⟨q,hq⟩ := ((r.long W high).rich Ω ε e).exists
  have w := r.invests.deploys (high.eventually (eventually_gt_atTop 0))
  let J (c : Plaque S) := Finset {d : b.Plaint (venues T) // d.Good U c}
  let F := pi fun c => (atTop : Filter (J c))
  have w' : Tendsto (fun j : ∀ c, J c =>
      ∑ c ∈ q.parts, (budget μ c - rk ((j c).sup fun d => P.couponW U W d.val)))
      F (𝓝 (Mask.deficit (P.giftW U W) (budget μ) q)) := by
    refine tendsto_finsetSum _ fun c _ => tendsto_const_nhds.sub ?_
    exact (continuous_rk.tendsto _).comp ((w c).stores.tends.comp (tendsto_pi.mp
      (show Tendsto id F F from tendsto_id) c))
  obtain ⟨j,hj⟩ := (w'.eventually (gt_mem_nhds hq)).exists
  exact ⟨q,j,fun _ hc d _ => d.property.mono (q.le hc),hj⟩


lemma Plays.within_of_le (h : f.Plays U P μ m k)
    {p : z.Domain} {c} (a : (z.table U).vote p ≤ k c)
    {d} (g : Banner.Plaint.Good d U c) : Within U P f p d := by
  obtain ⟨p',hp',tp'⟩ := h.test c d g
  have t := ((z.table U).merit h.primed.rate.ok p p').add tp'
  rw [hp',gap_eq_zero.mpr a, add_zero] at t
  exact squeeze_zero (fun _ => Camera.miss_nn ..) (fun _ => Camera.regret ..) t

lemma Plays.list_cost (h : f.Plays U P μ m k) (w : P.Deploys U μ W)
    {c : Plaque S} (J : Finset {d : b.Plaint (venues T) // d.Good U c})
    (p : z.Domain) (accept : ∀ d ∈ J, Within U P f p d.val) :
    gap ((z.table U).vote p) (k c) ≤
      (budget μ c - rk (J.sup fun d => P.couponW U W d.val)) * m := by
  choose v hv using fun c => (z.table U).surjective h.primed.rate.ok (k c)
  have t := h.campaign hv
  let span := fun i => J.sup fun d => P.saleW W d.val i
  -- Our probe passes even the span-test.
  have near : Cameras.Miss f.cameras U p span 0 := by
    classical
    unfold span; clear span
    induction J using Finset.induction_on with
    | empty =>
      simp only [Finset.sup_empty]
      exact t.well.black
    | insert _ _ _ ih =>
      simp only [Finset.sup_insert]
      exact t.well.join (Cost.of_tendsto (accept _ (Finset.mem_insert_self ..)))
        (ih (fun _ hd => accept _ (Finset.mem_insert_of_mem hd)))
  have tr : (widthTariff o T _ U W).Tracks span (J.sup fun d => P.couponW U W d.val) :=
    Tariff.Tracks.finset_sup fun d _ => w.tracks d.property
  -- The span shoots close to the kernel.
  have charge := t.well.charge
    (t.well.span _ (fun d => t.test c _ d.property) J) (t.gross c) tr
  rw [mul_zero,zero_add,← sub_mul] at charge

  rw [← hv]
  let b' := (z.table U).merit h.primed.rate.ok p (v c)
  obtain ⟨_,th,est⟩ := Cost.add near charge
  rw [zero_add] at th
  apply le_of_tendsto_of_tendsto b' th
  filter_upwards [est,t.well.good] with i hi hg
  apply le_trans _ hi
  -- In the first leg, pull the problem back to source.
  refine (gap_triangle (p i) ((f i).camera.shoot (span i)) (v c i)).trans (add_le_add ?_ ?_)
  · have g := (f i).camera.feed.gap_push ((f i).camera.feed.pull (p i)) ((f i).camera.plate (span i))
    rw [hg.epic.push_pull] at g
    exact g
  · exact le_add_of_nonneg_left (gap_nonneg ..)


theorem Plays.intersection (h : f.Plays U P μ m k)
    (w : P.Deploys U μ W) {Ω R} (rich : ListRich W U P μ Ω R)
    (allowed : ∀ d ∈ R, d.Good U Ω)
    (p : z.Domain) :
    (z.table U).vote p ≤ k Ω ↔ ∀ d ∈ R, Within U P f p d := by
  refine ⟨fun a d hd => h.within_of_le a (allowed d hd), ?_⟩
  intro yes
  let v := (z.table U).vote p
  have sum (s : Finset (Plaque S)) : gap v (s.inf k) ≤ ∑ c ∈ s, gap v (k c) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.inf_empty,Finset.sum_empty]
      exact (gap_eq_zero.mpr le_top).le
    | insert _ _ hc ih =>
      rw [Finset.inf_insert,Finset.sum_insert hc]
      exact (gap_inf₂_right ..).trans (add_le_add le_rfl ih)
  have hm := (h.primed.well x y).nonneg
  apply gap_eq_zero.mp
  refine le_antisymm (le_of_forall_pos_le_add fun ε e => ?_) (gap_nonneg ..)
  obtain ⟨q,J,hJ,low⟩ := rich (ε/(m+1)) (by positivity)
  rw [h.split Ω q,zero_add]
  refine (sum _).trans ((Finset.sum_le_sum (fun c hc =>
    h.list_cost w (J c) p (fun d hd => yes d.val (hJ c hc d hd)))).trans ?_)
  rw [← Finset.sum_mul]
  nlinarith only [mul_le_mul_of_nonneg_right low.le hm,
    div_mul_cancel₀ ε (show m+1 ≠ 0 by positivity), div_pos e (show 0 < m+1 by positivity)]


end Actual.Films

open Supply PIT Emission Cuisine.Tide Actual.Films
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
    {B : Backdrop} {S : FieldSetup F} {g : Foundry B S} {s : g.Shop}
    [GenericKit.{0}] {o : Outpost B} {I : Type} {U : UFrame I}
    {l : S.Scope o.p} {a : S.QuakeShape} [Serre.Available.{0}] [VelocityKit.{0}]
    {K : Career s U (fun _ => o.sys)} {T : I → Terrain l (fun _ => a)}
    {b : Banner l a} {w : I → ℝ} {f : K.Film w}
    {wide : Qty → Prop} {μ : Qty → ℝ} {k : K.Draft}

/-- All kernel subobjects are testable on raw plates in width;
one rich family suffices. -/
theorem Career.Engages.by_sensors
    (h : K.Engages T b f wide μ k) {t : Buoy I B.N.op}
    (d : wide t.fare) (vt : t.Valid K.lot) (Ω : Plaque S) :
    let P := K.offer T b t.toSticker
    let rich := ListRich (z := K.radio t) w U P (μ t.fare) Ω
    rich {r | r.Good U Ω} ∧
    Function.Surjective ((K.radio t).table U).vote ∧
    ∀ R, rich R → (∀ r ∈ R, r.Good U Ω) →
      ∀ p, (((K.radio t).table U).vote p ≤ k.k t Ω ↔
        ∀ r ∈ R, Within (z := K.radio t) (W := w) U P (K.footage f t) p r) := by
  have := h.runs.ci
  obtain ⟨_,plays⟩ := h.shows t d vt
  have red := h.redeemed (t := t.toSticker) ⟨d, vt.focal⟩
  exact ⟨listRich_all (z := K.radio t) red h.high Ω,
    ((K.radio t).table U).surjective plays.primed.rate.ok,
    fun _ => plays.intersection (red.invests.deploys plays.primed.pos)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
