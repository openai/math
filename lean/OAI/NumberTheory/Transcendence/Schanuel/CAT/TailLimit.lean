module

public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Tail
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.LimitCenters

/-!
# Transport of tails

Ultralimits, subspaces, rescaling.
-/

@[expose] public section
noncomputable section

open OAI.Analysis

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped unitInterval

open Filter
open scoped Topology

namespace UL

variable {ι : Type*} {U : Ultrafilter ι}
    {X : ι → Type*} [∀ i, MetricSpace (X i)] [∀ i, Space (X i)] [∀ i, Tail (X i)]
    {o : ∀ i, X i} {x y : ∀ i, X i} {a b : UL U o}

def tailNormUL (a b : UL U o) (s : ℝ) :=
  limUnder (U : Filter ι) fun i => tailNorm (a.rep i) (b.rep i) s

lemma rep_tailNormUL (a b : UL U o) (s : ℝ) :
    Tendsto (fun i => tailNorm (a.rep i) (b.rep i) s) U (𝓝 (tailNormUL a b s)) := by
  obtain ⟨C,hC⟩ := a.lim_rep.bounded.trans b.lim_rep.bounded.symm
  obtain ⟨q,_,hq⟩ := (isCompact_Icc (a := 0) (b := C)).ultrafilter_le_nhds'
    (U.map fun i => tailNorm (a.rep i) (b.rep i) s)
    (hC.mono fun _ hi => ⟨tailNorm_nonneg .., (tailNorm_le_dist ..).trans hi⟩)
  exact tendsto_nhds_limUnder ⟨q,hq⟩

lemma lim_tailNormUL (hx : Lim x a) (hy : Lim y b) (s : ℝ) :
    Tendsto (fun i => tailNorm (x i) (y i) s) U (𝓝 (tailNormUL a b s)) := by
  apply (rep_tailNormUL a b s).congr_dist
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun i => tailNorm_lip_pair (a.rep i) (b.rep i) (x i) (y i) s) ?_
  simpa using (a.lim_rep.dist hx).add (b.lim_rep.dist hy)

instance : Tail (UL U o) where
  tailNorm := tailNormUL
  tailNorm_nonneg a b s := ge_of_tendsto' (rep_tailNormUL a b s) (fun _ => tailNorm_nonneg ..)
  tailNorm_comm a b s := tendsto_nhds_unique (rep_tailNormUL a b s)
    ((rep_tailNormUL b a s).congr (fun _ => tailNorm_comm ..))
  tailNorm_antitone a b _ _ h := le_of_tendsto_of_tendsto' (rep_tailNormUL a b _) (rep_tailNormUL a b _)
    (fun _ => tailNorm_antitone _ _ h)
  tailNorm_of_nonpos a b _ h := tendsto_nhds_unique (rep_tailNormUL a b _)
    ((a.lim_rep.dist b.lim_rep).congr (fun _ => (tailNorm_of_nonpos _ _ h).symm))
  tailNorm_lip a b s t := le_of_tendsto' ((rep_tailNormUL a b s).sub (rep_tailNormUL a b t)).abs
    (fun _ => tailNorm_lip ..)
  tailNorm_triangle a b c _ _ hs ht := le_of_tendsto_of_tendsto' (rep_tailNormUL a c _)
    ((rep_tailNormUL a b _).add (rep_tailNormUL b c _)) (fun _ => tailNorm_triangle _ _ _ hs ht)
  tailNorm_chord_le a b c d _ _ hs ht t := le_of_tendsto_of_tendsto'
    (lim_tailNormUL (a.lim_rep.chord b.lim_rep tendsto_const_nhds)
      (c.lim_rep.chord d.lim_rep tendsto_const_nhds) _)
    (((rep_tailNormUL a c _).const_mul _).add ((rep_tailNormUL b d _).const_mul _))
    (fun _ => tailNorm_chord_le _ _ _ _ hs ht t)

lemma Lim.tFee' (hx : Lim x a) (hy : Lim y b)
    {r : ι → ℝ} {s : ℝ} (h : Tendsto r U (𝓝 s)) :
    Tendsto (fun i => tailNorm (x i) (y i) (r i)) U (𝓝 (tailNorm a b s)) := by
  apply (lim_tailNormUL hx hy s).congr_dist
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => tailNorm_lip (x i) (y i) s (r i)) ?_
  simpa using (h.const_sub s).abs

lemma Lim.tailNorm (hx : Lim x a) (hy : Lim y b) (s : ℝ) :
    Tendsto (fun i => tailNorm (x i) (y i) s) U (𝓝 (tailNorm a b s)) :=
  hx.tFee' hy tendsto_const_nhds

open MeasureTheory

instance [Free U] [∀ i, WSpace (X i)] [∀ i, WTail (X i)] :
    WTail (UL U o) where
  tailNorm_wCenter_le f g s := by
    obtain ⟨x,hx⟩ := exists_limC f
    obtain ⟨y,hy⟩ := exists_limC g
    refine le_of_tendsto_of_tendsto' (hx.wCenter.tailNorm hy.wCenter s) ?_
      (fun i => tailNorm_wCenter_le (x i) (y i) s)
    let P : C(Circle, ℝ) := ⟨_, continuous_tailNorm f.continuous g.continuous
      (continuous_const (y := s))⟩
    let p (i) : C(Circle, ℝ) := ⟨_, continuous_tailNorm (x i).continuous (y i).continuous
      (continuous_const (y := s))⟩
    change Tendsto (fun i => ∫ z, p i z ∂circleMeasure) _ (𝓝 (∫ z, P z ∂circleMeasure))
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hu : ∀ᶠ i in (U : Filter ι), ∀ z, dist (p i z) (P z) ≤ ε / 2 := by
      refine compact_test fun z w hw => ?_
      have ht : Tendsto (fun i => p i (z i)) U (𝓝 (P w)) := (hx hw).tailNorm (hy hw) s
      exact (ht.dist ((P.continuous.tendsto w).comp hw)).eventually
        (ge_mem_nhds (by simpa using half_pos hε))
    filter_upwards [hu] with i hi
    -- As in UL.loop_integral_tendsto.
    rw [dist_eq_norm_sub, ← integral_sub (loop_integrable (p i).continuous)
      (loop_integrable P.continuous)]
    refine (norm_integral_le_of_norm_le_const (C := ε / 2) (.of_forall fun z => ?_)).trans_lt ?_
    · simpa [← dist_eq_norm_sub] using hi z
    · simpa using half_lt_self hε

end UL

section Scale

variable {X Y : Type*} [MetricSpace X] [Space X] [MetricSpace Y] [Space Y] [Tail Y]

/-- Pull back from a space measured in units of size `c`. -/
@[implicit_reducible]
def Tail.ofScale (i : X → Y) {c : ℝ} (hc : 0 < c)
    (hi : ∀ x y, c * dist (i x) (i y) = dist x y) : Tail X where
  tailNorm x y s := c * tailNorm (i x) (i y) (s / c)
  tailNorm_nonneg x y s := mul_nonneg hc.le (tailNorm_nonneg ..)
  tailNorm_comm x y s := congrArg _ (tailNorm_comm ..)
  tailNorm_antitone x y _ _ h := mul_le_mul_of_nonneg_left
    (tailNorm_antitone _ _ (div_le_div_of_nonneg_right h hc.le)) hc.le
  tailNorm_of_nonpos x y s hs := by
    rw [tailNorm_of_nonpos _ _ (div_nonpos_of_nonpos_of_nonneg hs hc.le), hi]
  tailNorm_lip x y s t := by
    rw [← mul_sub, abs_mul, abs_of_pos hc]
    refine (mul_le_mul_of_nonneg_left (tailNorm_lip ..) hc.le).trans ?_
    rw [← sub_div, abs_div, abs_of_pos hc, mul_div_cancel₀ _ hc.ne']
  tailNorm_triangle x y z s t hs ht := by
    rw [← mul_add, add_div]
    exact mul_le_mul_of_nonneg_left
      (tailNorm_triangle _ _ _ (div_nonneg hs hc.le) (div_nonneg ht hc.le)) hc.le
  tailNorm_chord_le x y z w r s hr hs t := by
    have ichord (x y : X) : i (chord x y t) = chord (i x) (i y) t := by
      apply eq_chord <;> apply le_of_mul_le_mul_right _ hc <;> rw [mul_comm _ c, hi]
      · rw [dist_chord_left, mul_assoc, mul_comm _ c, hi]
      · rw [dist_chord_right, mul_assoc, mul_comm _ c, hi]
    rw [ichord, ichord, add_div, mul_div_assoc, mul_div_assoc (t : ℝ)]
    refine (mul_le_mul_of_nonneg_left
      (tailNorm_chord_le _ _ _ _ (div_nonneg hr hc.le) (div_nonneg hs hc.le) t) hc.le).trans_eq ?_
    ring

lemma WTail.ofScale [WSpace X] [WSpace Y] [WTail Y]
    (i : X → Y) {c : ℝ} (hc : 0 < c) (hi : ∀ x y, c * dist (i x) (i y) = dist x y)
    (hw : WMap i) :
    letI := Tail.ofScale i hc hi
    WTail X := by
  let := Tail.ofScale i hc hi
  constructor
  intro f g s
  change c * tailNorm _ _ (s/c) ≤ ∫ z, c * tailNorm (i (f z)) (i (g z)) (s/c) ∂circleMeasure
  let F : C(Circle, Y) := ⟨_, hw.continuous.comp f.continuous⟩
  let G : C(Circle, Y) := ⟨_, hw.continuous.comp g.continuous⟩
  rw [hw.map f F (fun _ => rfl), hw.map g G (fun _ => rfl),
    MeasureTheory.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (tailNorm_wCenter_le ..) hc.le

@[implicit_reducible]
def Tail.ofIsometry (i : X → Y) (hi : Isometry i) : Tail X where
  tailNorm x y := tailNorm (i x) (i y)
  tailNorm_nonneg x y := tailNorm_nonneg _ _
  tailNorm_comm x y := tailNorm_comm _ _
  tailNorm_antitone x y := tailNorm_antitone _ _
  tailNorm_of_nonpos x y s hs := (tailNorm_of_nonpos _ _ hs).trans (hi.dist_eq x y)
  tailNorm_lip x y := tailNorm_lip _ _
  tailNorm_triangle x y z := tailNorm_triangle _ _ _
  tailNorm_chord_le x y z w _ _ hr hs t := by
    rw [hi.map_chord, hi.map_chord]
    exact tailNorm_chord_le _ _ _ _ hr hs t

lemma WTail.ofIsometry [WSpace X] [WSpace Y] [WTail Y]
    (i : X → Y) (hi : Isometry i) (hw : WMap i) :
    letI := Tail.ofIsometry i hi
    WTail X := by
  let := Tail.ofIsometry i hi
  constructor
  intro f g s
  let F : C(Circle, Y) := ⟨_, hw.continuous.comp f.continuous⟩
  let G : C(Circle, Y) := ⟨_, hw.continuous.comp g.continuous⟩
  change tailNorm (i _) (i _) s ≤ _
  rw [hw.map f F (fun _ => rfl), hw.map g G (fun _ => rfl)]
  exact tailNorm_wCenter_le ..

end Scale

end OAI.NumberTheory.Transcendence.Schanuel.CAT
