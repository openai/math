module

public import OAI.NumberTheory.Langlands.LatticeModifications.ArchLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid.Power
import OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid.ArchGridAsymptotic
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic
import OAI.NumberTheory.Langlands.CAT0Ray

/-!
# Ruler comparisons

Sharp and gentle row estimates in scaled chart coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid
open _root_.Filter _root_.Topology Real Mesh EN Compression
open scoped Matrix.Norms.Operator

lemma wide_nonempty (x : Chip) (m : Micro) : ∃ ℓ, Wide x m ℓ := by
  refine ⟨_,le_rfl,le_max_of_le_left ?_⟩
  rw [exp_le_exp, neg_le_neg_iff, ← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le m.lg_gt.le (by norm_num)

lemma uniformWide {x : Chip} {I : Type*} {l : Filter I} {m : I → Micro} {P : I → ℝ → Prop}
    (h : ∀ (ℓ : I → ℝ), (∀ᶠ i in l, Wide x (m i) (ℓ i)) → ∀ᶠ i in l, P i (ℓ i)) :
    ∀ᶠ i in l, ∀ ℓ, Wide x (m i) ℓ → P i ℓ := by
  have step i : ∃ a, Wide x (m i) a ∧ (P i a → ∀ b, Wide x (m i) b → P i b) := by
    by_cases hi : ∀ b, Wide x (m i) b → P i b
    · exact (wide_nonempty x _).imp fun _ h => ⟨h,fun _ => hi⟩
    · push Not at hi
      exact hi.imp fun _ h => ⟨h.1,fun e => (h.2 e).elim⟩
  choose a ha hg using step
  exact (h a (.of_forall ha)).mono hg

variable {F : Type} [Field F] [NumberField F]
  (S : FieldSetup F) (q : Gears) (x : Chip) (m : Micro)

abbrev Z := coord q x m S.chart

structure Ruler (ℓ δ : ℝ) : Prop where
  spotPair : ∀ g ∈ S.chart.cube (spot m), ∀ h ∈ S.chart.cube (spot m),
    Snug m S.chassis.dst S.chassis.src (scale q x m) (Z S q x m g - Z S q x m h)
      (S.offsetW (h⁻¹*g))
  pair : ∀ g ∈ (S.chartAt x.style).cube ℓ, ∀ h ∈ (S.chartAt x.style).cube ℓ,
    ‖(S.offsetW (h⁻¹*g)).val - 1‖ ≤ m.lg * ℓ ∧
    Dial m δ S.chassis.dst S.chassis.src (scale q x m) (Z S q x m g - Z S q x m h)
      (S.offsetW (h⁻¹*g))

theorem ruler (hs : S.OkLie) {I : Type*} {U : UFrame I} {m : I → Micro}
    {ℓ : I → ℝ} (hm : BigMicro U m) (hl : ∀ᶠ i in U.f, Wide x (m i) (ℓ i))
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ i in U.f, Ruler S q x (m i) (ℓ i) δ := by
  have spotC (C : ℝ) (hC : 0 < C) :
      ∀ᶠ i in U.f, C*spot (m i) ≤ exp (-((m i).lg ^ 4)) := by
    growth unfold [spot] [hm.scale,hC]
  have t := side_small hm x hl
  have sideC (C : ℝ) (_ : 0 < C) : ∀ᶠ i in U.f, C*ℓ i ≤ δ := by
    have l := (t.mono_right nhdsWithin_le_nhds).const_mul C
    rw [mul_zero] at l
    exact l.eventually (ge_mem_nhds hd)
  have spotT := narrow_small hm (.of_forall fun i => spot_side (m i))
  filter_upwards [dial hs q x none hm spotT spotC, dial hs q x x.style hm t sideC] with i a b
  exact ⟨fun g hg h hh => (a g hg h hh).2,b⟩

variable {S q x m} {ℓ δ : ℝ} (ruler : Ruler S q x m ℓ δ) {g h : Offset S.n F}

include ruler in
lemma Ruler.snug (a) (hg : a*g ∈ S.chart.cube (spot m))
    (hh : a*h ∈ S.chart.cube (spot m)) :
    Snug m S.chassis.dst S.chassis.src (scale q x m) (Z S q x m (a*g) - Z S q x m (a*h))
      (S.offsetW (h⁻¹*g)) := by
  rw [show h⁻¹*g = (a*h)⁻¹*(a*g) by group]
  exact ruler.spotPair _ hg _ hh

include ruler in
lemma Ruler.move (a) (hg : a*g ∈ S.chart.cube (spot m)) (hh : a*h ∈ S.chart.cube (spot m)) (b) :
    ‖(S.move b (h⁻¹*g)).val - 1‖ ≤
      m.lg * ‖Z S q x m (a*g) - Z S q x m (a*h)‖ / scale q x m := by
  cases b with
  | none => exact (ruler.snug a hg hh).bound
  | some _ =>
    have := scale_pos q x m
    simp [FieldSetup.move]
    positivity

include ruler in
lemma Ruler.loose_le (hs : ℓ ≤ exp (-(m.lg ^ 7))) (hg : g ∈ (S.chartAt x.style).cube ℓ)
    (hh : h ∈ (S.chartAt x.style).cube ℓ) (b) :
    ‖(S.move b (h⁻¹*g)).val - 1‖ ≤ loose m := by
  cases b with
  | none => exact (ruler.pair _ hg _ hh).1.trans (mul_le_mul_of_nonneg_left hs m.lg_pos.le)
  | some _ =>
    simp [FieldSetup.move,loose]
    positivity

private lemma dir {X : Type*} [MetricSpace X] [Zero X] [CAT0 X] [CompleteSpace X]
    {v w : RayBeam X} {a : ℝ}
    (h : ∀ d, 0 ≤ d → dist (v.point d) (w.point d) ≤ d*a) :
    dist v.dir w.dir ≤ a := by
  apply le_of_tendsto (Tits.tendsto_ratio _ _ 0 0)
  filter_upwards [eventually_gt_atTop 0] with d hd
  rw [v.dir_ray hd.le,w.dir_ray hd.le]
  exact (div_le_iff₀' hd).mpr (h d hd.le)

variable {p : Nat.Primes} {l : m.Leaf}

lemma pair_together (x : Chip) {T U : S.chassis.Songs p m l}
    (hp : RealPair S x ℓ g h T U) (r : S.chassis.Row m l) {d} (hd : 0 ≤ d) :
    Together T U r (S.move _ (h⁻¹*g)) x d :=
  ⟨hp.input_left r,hp.input_right r,hd,hp.fully r _⟩

variable {A : Type} {g : A → Offset S.n F}
  {T : A → S.chassis.Songs p m none} {B : ℝ}

lemma array_together (x : Chip) (ha : RealArray S x ℓ B g T) (i j : A) {r}
    (hr : watch S r) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ),
      Together (T i) (T j) r (S.move _ ((g j)⁻¹*g i)) x d := by
  obtain ⟨D,hD,hsee⟩ := ha.see i j r hr
  filter_upwards [Ioo_mem_nhdsGT (div_pos hD (tick_pos x m none))] with d hd
  refine ⟨ha.input i r hr,ha.input j r hr,hd.1.le,?_⟩
  exact hsee.mono ((le_div_iff₀' (tick_pos ..)).mp hd.2.le)

variable {K : LabelKit} {R : RateAtlas K} {G : Geo K}
  {Q : Choir R G p} {t : Tuner}
  (cfg : Drive S.chassis t q x m Q)
  [ShellAPI] [RealAPI] [ReadAPI] [SpliceAPI] [ThermalAPI]

include cfg ruler

theorem Drive.sharp (ha : RealArray S x ℓ B g T) (i j : A)
    (a) (hi : a*g i ∈ S.chart.cube (spot m)) (hj : a*g j ∈ S.chart.cube (spot m)) :
    Sharp x (Z S q x m (a*g i)) (Z S q x m (a*g j)) (Q.vibe t (T i)) (Q.vibe t (T j)) := by
  intro hz k
  filter_upwards [array_together x ha i j (r := .inl k) trivial] with d hd
  exact cfg.smooth hd (ruler.snug a hi hj) hz

variable {g : Offset S.n F}

omit [ThermalAPI] in
theorem Drive.gentle_worker (hs : ℓ ≤ exp (-(m.lg ^ 7)))
    {w : m.Worker} {T U : S.chassis.Songs p m (some w)}
    (hp : RealPair S x ℓ g h T U) :
    Gentle x 0 0 (Q.vibe t T) (Q.vibe t U) := by
  intro _ r
  refine dir (fun d hd => ?_)
  rw [detail, zero_add]
  exact cfg.worker (pair_together x hp r hd) (ruler.loose_le hs hp.left hp.right _)

theorem Drive.gentle {T U : S.chassis.Songs p m l} (hp : RealPair S x ℓ g h T U)
    (a) (hg : a*g ∈ S.chart.cube (spot m)) (hh : a*h ∈ S.chart.cube (spot m)) :
    Gentle x (Z S q x m (a*g)) (Z S q x m (a*h)) (Q.vibe t T) (Q.vibe t U) := by
  intro hz
  have move (b) : ‖(S.move b (h⁻¹*g)).val - 1‖ ≤ tight q x m := by
    refine (ruler.move a hg hh b).trans ?_
    have := scale_pos q x m
    unfold tight
    gcongr
  intro r
  refine dir (fun d hd => ?_)
  cases l with
  | none =>
    rcases r with j|j
    · have p : 1 ≤ m.M := (one_le_exp_iff.mpr zero_le_one).trans m.gt.le
      have e := cfg.smooth (pair_together x hp (.inl j) hd)
        (ruler.snug a hg hh)
        (hz.trans (rpow_le_rpow_of_exponent_le p (by norm_num)))
      rw [detail, mul_add, ← sub_le_iff_le_add']
      exact (le_of_abs_le e).trans (mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le p (by norm_num)) hd)
    · rw [detail, zero_add]
      exact cfg.osc (pair_together x hp (.inr j) hd) (move _)
  | some w =>
    rw [detail, zero_add]
    exact cfg.worker (pair_together x hp r hd) ((move _).trans cfg.quiet.tight_le)

end OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid
