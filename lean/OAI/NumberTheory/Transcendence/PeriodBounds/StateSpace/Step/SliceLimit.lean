module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Slice
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Surface
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Ambient
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Lift
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Calculus

/-!
# Convergence of slicing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace SliceAux

variable [Digit] {t : Therm}

def u (p : Tail) (s : t.Span) : Therm :=
  match p with | .low => t.bottom s | .high => t.top s

variable {A : Arena}

def probe (p : Tail) (s : t.Span) {X : Type} [Alphabet X] [AddCommGroup X]
    (x : A X) : A X :=
  match p with
  | .low => Arena.lowOut x (A.anchor X s)
  | .high => Arena.highOut x (A.anchor X s)

section
variable [Arena.Facts] (s : t.Span) {X : Type} [Alphabet X] [AddCommGroup X]

lemma capped (p) {x : A X} (hx : Arena.Caps t.l t.u x) :
    Arena.Caps (u p s).l (u p s).u (probe p s x) := by
  have g := Arena.caps_anchor (X := X) A (le_refl (s:ℝ)) (le_refl _)
  cases p
  · simpa only [min_eq_left s.prop.1,min_eq_right s.prop.2] using! hx.lowOut g
  · simpa only [max_eq_right s.prop.1,max_eq_left s.prop.2] using! hx.highOut g

lemma sq_probe (x y : A X) :
    dist (probe .low s x) (probe .low s y) ^ 2 +
    dist (probe .high s x) (probe .high s y) ^ 2 ≤ dist x y ^ 2 := by
  refine (Arena.dist_grade ..).trans ?_
  rw [sq_pack, dist_self, zero_pow (by decide), add_zero]

lemma dist_probe (p) (x y : A X) :
    dist (probe p s x) (probe p s y) ≤ dist x y := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg]
  cases p <;> linarith only [sq_probe s x y,
    sq_nonneg (dist (probe .low s x) (probe .low s y)),
    sq_nonneg (dist (probe .high s x) (probe .high s y))]

end

variable {ι : Type} [Finite ι]
open AmbientSpace

def scene (p) (s : t.Span) (x : StateSpace A t ι) (B : DigitBand ι) : AmbientSpace A (u p s) ι :=
  embed _ (probe p s (x.restrict B))

def shadow (p) (s : t.Span) (x : StateSpace A t ι) : AmbientSpace A (u p s) ι :=
  limUnder atTop (scene p s x)

def slice (p) (s : t.Span) (x : StateSpace A t ι) : StateSpace A (u p s) ι :=
  ofVal (form _ (fun n => probe p s (x.rho n)))

section
variable [AmbientFacts] [SliceComparison]

lemma compare (w : ℝ) (a : Bond) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
    ∀ (p) (s : t.Span) {S} {x : StateSpace A t ι}, x.Close a S →
      ∀ {n}, b.Ready S n → ∀ {B C}, radial n ≤ B → B ≤ C →
        dist (scene p s x C) (scene p s x B) ≤ b.fee n := by
  obtain ⟨b,h⟩ := SliceComparison.slice_compare ι w a
  refine ⟨b, ?_⟩
  intro A _ _ t hw p s S x hx n hn B C hB hC
  -- as ThermalShift.view_iff
  unfold scene
  rw [← embed_grow hC, dist_embed]
  specialize h hw hx hn hB hC s
  cases p
  · exact h.1
  · exact h.2

end

variable [AmbientFacts] [Arena.Facts] [CoreFacts] [A.FlagInterpolation] [A.Fold]

lemma dist_scene (p) (s : t.Span) (x y : StateSpace A t ι) (B) :
    dist (scene p s x B) (scene p s y B) ≤ dist x y := by
  rw [scene, scene, dist_embed]
  exact (dist_probe ..).trans (dist_restrict B (lives x) (lives y))

variable [SliceComparison]

lemma tendsto (p) (s : t.Span) (x : StateSpace A t ι) : Tendsto (scene p s x) atTop (𝓝 (shadow p s x)) := by
  suffices h : Cauchy (map (scene p s x) atTop) from h.le_nhds_lim
  refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε he => ?_⟩
  have q : 0 < ε/4 := by positivity
  obtain ⟨y,⟨a,ha⟩,hy⟩ := Metric.mem_closure_iff.mp (dense_localized x) _ q
  obtain ⟨b,h⟩ := compare (ι := ι) t.width a
  obtain ⟨n,hn,f⟩ := ((b.ready_eventually 1).and (b.tendsto_fee.eventually_lt_const q)).exists
  refine ⟨Metric.ball (scene p s y (radial n)) (ε/2), ?_, ?_⟩
  · apply mem_map.mpr
    filter_upwards [eventually_ge_atTop (radial n)] with C hC
    exact Metric.mem_ball.mpr ((dist_triangle ..).trans_lt ((add_lt_add
      ((dist_scene p s x y C).trans_lt hy) ((h le_rfl p s ha hn le_rfl hC).trans_lt f)).trans_le
      (by linarith)))
  · intro z hz w hw
    exact (dist_triangle_right ..).trans_lt ((add_lt_add (Metric.mem_ball.mp hz)
      (Metric.mem_ball.mp hw)).trans_le (by linarith))

lemma rate (w : ℝ) (a : Bond) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
    ∀ (p) (s : t.Span) {S} {x : StateSpace A t ι}, x.Close a S →
      (shadow p s x).Close b S ∧
      ∀ {n}, b.Ready S n → ∀ {B}, radial n ≤ B →
        dist (shadow p s x) (scene p s x B) ≤ b.fee n := by
  obtain ⟨b,h⟩ := compare (ι := ι) w a
  refine ⟨b, ?_⟩
  intro A _ _ t hw p s S x hx
  have r {n} (hn : b.Ready S n) {B} (hB : radial n ≤ B) :
      dist (shadow p s x) (scene p s x B) ≤ b.fee n :=
    le_of_tendsto ((tendsto p s x).dist tendsto_const_nhds)
      ((eventually_ge_atTop B).mono fun _ => h hw p s hx hn hB)
  exact ⟨fun n hn => ⟨_, capped s p (caps_restrict _ x), r hn le_rfl⟩, r⟩

lemma loc (p) (s : t.Span) (x : StateSpace A t ι) (hx : x.Localized) : (shadow p s x).Localized := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,h⟩ := rate (ι := ι) t.width a
  exact ⟨b,(h le_rfl p s ha).1⟩

lemma con (p) (s : t.Span) : Continuous (shadow p s : StateSpace A t ι → _) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    rw [NNReal.coe_one, one_mul]
    exact le_of_tendsto ((tendsto p s x).dist (tendsto p s y))
      (.of_forall fun _ => dist_scene ..)).continuous

lemma val_slice (p) (s : t.Span) (x : StateSpace A t ι) : (slice p s x).val = shadow p s x := by
  have h : Holds (fun n => probe p s (x.rho n)) (shadow p s x) :=
    holds_of_tendsto (((tendsto p s x).comp tendsto_radial).mono_left filt_le)
  rw [slice, (holds_form h.near).unique h]
  exact val_map (con p s) (loc p s) x

lemma tends (p) (s : t.Span) (x : StateSpace A t ι) : Tendsto (scene p s x) atTop (𝓝 (slice p s x).val) := by
  rw [val_slice]; exact tendsto p s x

lemma locality (p) (s : t.Span) {x : StateSpace A t ι} (hx : x.Localized) : (slice p s x).Localized := by
  change (slice p s x).val.Localized; rw [val_slice]; exact loc p s x hx

lemma continuous_slice (p) (s : t.Span) : Continuous (slice p s : StateSpace A t ι → _) := by
  rw [continuous_iff_val]; simp only [val_slice]; exact con p s

lemma sq_slice (s : t.Span) (x x' : StateSpace A t ι) :
    dist (x.sliceLow s) (x'.sliceLow s) ^ 2 +
      dist (x.sliceHigh s) (x'.sliceHigh s) ^ 2 ≤
      dist x x' ^ 2 := by
  rw [← dist_val (x.sliceLow s), ← dist_val (x.sliceHigh s)]
  refine le_of_tendsto ((((tends .low s x).dist (tends .low s x')).pow 2).add
    (((tends .high s x).dist (tends .high s x')).pow 2)) ?_
  refine .of_forall fun B => ?_
  simp only [scene, dist_embed]
  exact (sq_probe ..).trans (pow_le_pow_left₀ dist_nonneg (dist_restrict B (lives x) (lives x')) 2)

lemma slice_rate (w : ℝ) (a : Bond) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ {S : ℝ} (s : t.Span) {x : StateSpace A t ι}, x.Close a S →
      (x.sliceLow s).Close b S ∧ (x.sliceHigh s).Close b S ∧
      ∀ {n}, b.Ready S n → ∀ {B}, radial n ≤ B →
        dist (x.sliceLow s).val
          (AmbientSpace.embed (t.bottom s) (Arena.lowOut (x.restrict B) (A.anchor _ s))) ≤
          b.fee n ∧
        dist (x.sliceHigh s).val
          (AmbientSpace.embed (t.top s) (Arena.highOut (x.restrict B) (A.anchor _ s))) ≤
          b.fee n := by
  obtain ⟨b,h⟩ := rate (ι := ι) w a
  refine ⟨b, ?_⟩
  intro A _ _ t hw S s x hx
  obtain ⟨c,k⟩ := h hw .low s hx
  obtain ⟨d,j⟩ := h hw .high s hx
  rw [← val_slice] at c k d j
  exact ⟨c,d,fun hn _ hB => ⟨k hn hB, j hn hB⟩⟩

end SliceAux

theorem SliceRateLaw.of_prerequisites [AmbientSpace.AmbientFacts] [Arena.Facts] [CoreFacts]
    [SliceComparison] : SliceRateLaw where
  slice_rate := SliceAux.slice_rate

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
