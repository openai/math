module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.DBar
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Continuous norms for the lines. Uniform norm setup.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Ambient Banach space for uniform norm calculations. -/
abbrev Pool (X : Type) : Type := lp (fun _ : X => ℂ) ⊤

structure Weight (X : Type) where
  wt : X → ℝ
  pos (x : X) : 0 < wt x

namespace Weight
variable {X : Type} (w : Weight X) {x : X} {f e : X → ℂ} {B : ℝ}

def size (f : X → ℂ) (x : X) : ℝ := ‖f x‖ * w.wt x

lemma nonneg (f : X → ℂ) (x : X) : 0 ≤ w.size f x :=
  mul_nonneg (norm_nonneg _) (w.pos _).le

lemma size_pos (hf : f x ≠ 0) : 0 < w.size f x :=
  mul_pos (norm_pos_iff.mpr hf) (w.pos _)

lemma size_zero (hf : f x = 0) : w.size f x = 0 := by simp [size, hf]

lemma size_mul (f g : X → ℂ) (x : X) : w.size (f * g) x = ‖f x‖ * w.size g x := by
  rw [size, Pi.mul_apply, norm_mul, mul_assoc, size]

lemma ratio (f : X → ℂ) (he : e x ≠ 0) :
    w.size f x = ‖(f / e) x‖ * w.size e x := by
  rw [← w.size_mul, size, size, Pi.mul_apply, Pi.div_apply, div_mul_cancel₀ _ he]

lemma ratio_le (he : e x ≠ 0) {C : ℝ} (h : (w.size e x)⁻¹ ≤ C) (hb : w.size f x ≤ B) :
    ‖(f / e) x‖ ≤ B * C := by
  rw [← mul_inv_cancel_right₀ (w.size_pos he).ne' ‖(f / e) x‖, ← w.ratio f he]
  exact mul_le_mul hb h (inv_nonneg.mpr (w.nonneg ..)) ((w.nonneg ..).trans hb)

lemma size_cont [TopologicalSpace X] (hf : ContinuousAt (f / e) x)
    (he : ContinuousAt (w.size e) x) (hn : ∀ᶠ y in 𝓝 x, e y ≠ 0) :
    ContinuousAt (w.size f) x :=
  (hf.norm.mul he).congr (hn.mono fun _ hy => (w.ratio f hy).symm)

/-- Read elements of the sup-space, with weights. -/
def read : Pool X →ₗ[ℂ] (X → ℂ) where
  toFun u x := u x / w.wt x
  map_add' _ _ := funext fun _ => add_div ..
  map_smul' _ _ := funext fun _ => mul_div_assoc ..

lemma norm_at (u : Pool X) (x : X) : w.size (w.read u) x = ‖u x‖ := by
  change ‖u x / (w.wt x : ℂ)‖ * w.wt x = _
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (w.pos x).le,
    div_mul_cancel₀ _ (w.pos x).ne']

lemma le_norm (u : Pool X) (x : X) : w.size (w.read u) x ≤ ‖u‖ := by
  rw [w.norm_at]
  exact lp.norm_apply_le_norm (by simp) _ _

lemma norm_le {u : Pool X} (hB : 0 ≤ B) (h : ∀ x, w.size (w.read u) x ≤ B) : ‖u‖ ≤ B :=
  lp.norm_le_of_forall_le hB (fun x => (w.norm_at _ x).symm.le.trans (h x))

lemma read_injective : Function.Injective w.read :=
  (injective_iff_map_eq_zero _).mpr fun _ hu =>
    norm_le_zero_iff.mp <| w.norm_le le_rfl fun x => by rw [hu, w.size_zero rfl]

lemma mem_read (h : ∀ x, w.size f x ≤ B) : ∃ u : Pool X, w.read u = f := by
  let p (x : X) := f x * w.wt x
  have hp : Memℓp p ⊤ := by
    refine memℓp_infty ⟨B, ?_⟩
    rintro _ ⟨x,rfl⟩
    change ‖f x * (w.wt x : ℂ)‖ ≤ B
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (w.pos x).le]
    exact h x
  exact ⟨⟨p,hp⟩, funext fun x =>
    mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (w.pos x).ne')⟩

variable [TopologicalSpace X] [CompactSpace X]

lemma mem_read_of_cont (h : Continuous (w.size f)) : ∃ u : Pool X, w.read u = f :=
  have ⟨_,hb⟩ := (isCompact_range h).bddAbove
  w.mem_read (fun x => hb (mem_range_self x))

lemma tendsto_of_joint {ι : Type*} {l : Filter ι} {u : ι → Pool X} {v : Pool X}
    (h : ∀ x : X, Tendsto (fun p : ι × X => w.size (w.read (u p.1) - w.read v) p.2)
      (l ×ˢ 𝓝 x) (𝓝 0)) : Tendsto u l (𝓝 v) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have joint : ∀ᶠ p : ι × X in l ×ˢ 𝓝ˢ (univ : Set X),
      w.size (w.read (u p.1) - w.read v) p.2 < ε/2 := by
    simp only [isCompact_univ.prod_nhdsSet_eq_biSup, eventually_iSup]
    exact fun x _ => (h x).eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [joint.curry] with i hi
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (w.norm_le (half_pos hε).le (fun x => ?_)) (half_lt_self hε)
  rw [map_sub]
  exact ((hi.filter_mono (nhds_le_nhdsSet (mem_univ x))).self_of_nhds).le

end Weight

namespace Line

variable [IsSurface S] [CompactSpace S] {L M : Line S} {f g h s t e : S → ℂ} {x : S} {z : ℂ}
variable {a b : S → ℂ} {c : Tile S}

/-- Fiber norm. -/
def ink (L : Line S) : Weight S :=
  ⟨L.exists_weight.choose, L.exists_weight.choose_spec.1⟩

lemma Frame.ink_cont (he : L.Frame e x) : ContinuousAt (L.ink.size e) x :=
  L.exists_weight.choose_spec.2 e x he

lemma Smooth.ink_cont (hs : L.Smooth s x) : ContinuousAt (L.ink.size s) x :=
  L.ink.size_cont (hs.ratio (L.here x)).continuousAt (L.here x).ink_cont (L.ev_ne x)

/-- Fiber norm for L-valued (0,1)-forms. -/
def dye (L : Line S) : Weight S :=
  ⟨(K S).ink.wt * L.ink.wt, fun x => mul_pos ((K S).ink.pos x) (L.ink.pos x)⟩

lemma dye_mul (L : Line S) (a s : S → ℂ) (x : S) :
    L.dye.size (a * s) x = (K S).ink.size a x * L.ink.size s x := by
  simp only [Weight.size, dye, Pi.mul_apply, norm_mul]; ring

lemma Frame.dye_cont (he : L.Frame e x) (hx : x ∈ c.target) :
    ContinuousAt (L.dye.size (dyed c e)) x :=
  ((frame_dh (coords c hx)).ink_cont.mul he.ink_cont).congr <| Eventually.of_forall fun _ => by
    rw [dyed, dye_mul]
    simp [Weight.size, bar]

lemma Clean.dye_cont (ha : L.Clean a x) : ContinuousAt (L.dye.size a) x := by
  obtain ⟨c,hx⟩ : ∃ c : Tile S, x ∈ c.target := ⟨_,Tile.mem_here x⟩
  apply L.dye.size_cont (ha c hx _ (L.here x)).continuousAt ((L.here x).dye_cont hx)
  filter_upwards [c.open_target.eventually_mem hx, (L.here x).eventually] using
    fun _ hy he => he.dyed_ne hy

lemma barr_size_cont (hf : ∀ᶠ y in 𝓝 x, Soft f y) :
    ContinuousAt ((K S).ink.size (barr f)) x := by
  have he : (bare S).Frame 1 x := bare_frame
  refine (((he.1.color hf).clean.dye_cont).div he.ink_cont
    ((bare S).ink.size_pos he.2).ne').congr ?_
  exact Eventually.of_forall fun y => by
    have hn : (bare S).ink.size 1 y ≠ 0 := ((bare S).ink.size_pos one_ne_zero).ne'
    rw [Pi.div_apply, dye_mul, mul_div_cancel_right₀ _ hn]

end Line

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
