module

public import OAI.Analysis.Harmonic.Composition

@[expose] public section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel
open Filter Topology Metric Set

/-- A decreasing limit of continuous subharmonic functions. -/
def SubharmonicLimit (f : ℂ → ℝ) (s : Set ℂ) : Prop :=
  ∃ p : ℕ → ℂ → ℝ, (∀ n, Subharmonic (p n) s) ∧
    (∀ z ∈ s, Antitone fun n => p n z) ∧
    ∀ z ∈ s, Tendsto (fun n => p n z) atTop (𝓝 (f z))

variable {f g : ℂ → ℝ} {s t : Set ℂ}

theorem SubharmonicLimit.of_subharmonic (hf : Subharmonic f s) : SubharmonicLimit f s :=
  ⟨fun _ => f, fun _ => hf, fun _ _ => antitone_const, fun _ _ => tendsto_const_nhds⟩

namespace SubharmonicLimit

theorem mono (hf : SubharmonicLimit f s) (ht : t ⊆ s) : SubharmonicLimit f t := by
  obtain ⟨p, hp, ha, hl⟩ := hf
  exact ⟨p, fun n => (hp n).mono ht, fun z hz => ha z (ht hz), fun z hz => hl z (ht hz)⟩

theorem congr (hf : SubharmonicLimit f s) (he : EqOn g f s) : SubharmonicLimit g s := by
  obtain ⟨p, hp, ha, hl⟩ := hf
  exact ⟨p, hp, ha, fun z hz => by rw [he hz]; exact hl z hz⟩

theorem const (a : ℝ) : SubharmonicLimit (fun _ => a) s :=
  of_subharmonic (Subharmonic.const _)

theorem add (hf : SubharmonicLimit f s) (hg : SubharmonicLimit g s) : SubharmonicLimit (fun z => f z + g z) s := by
  obtain ⟨p, hp, ha, hl⟩ := hf
  obtain ⟨q, k, b, l⟩ := hg
  exact ⟨fun n z => p n z + q n z,
    fun n => (hp n).add (k n),
    fun z hz _ _ h => add_le_add (ha z hz h) (b z hz h),
    fun z hz => (hl z hz).add (l z hz)⟩

theorem nonneg_mul (hf : SubharmonicLimit f s) {a : ℝ} (ha : 0 ≤ a) : SubharmonicLimit (fun z => a * f z) s := by
  obtain ⟨p, hp, h, hl⟩ := hf
  exact ⟨fun n z => a * p n z, fun n => (hp n).nonneg_mul ha,
    fun z hz _ _ hn => mul_le_mul_of_nonneg_left (h z hz hn) ha,
    fun z hz => (hl z hz).const_mul _⟩

theorem div_nonneg (hf : SubharmonicLimit f s) {a : ℝ} (ha : 0 ≤ a) : SubharmonicLimit (fun z => f z / a) s :=
  (hf.nonneg_mul (inv_nonneg.mpr ha)).congr fun _ _ => div_eq_inv_mul ..

theorem add_const (hf : SubharmonicLimit f s) (a : ℝ) : SubharmonicLimit (fun z => f z + a) s := hf.add (const _)

theorem sum {ι : Type*} {u : Finset ι} {F : ι → ℂ → ℝ} (h : ∀ i ∈ u, SubharmonicLimit (F i) s) :
    SubharmonicLimit (fun z => ∑ i ∈ u, F i z) s := by
  classical
  induction u using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert i u hi ihu =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ihu fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem sup (hf : SubharmonicLimit f s) (hg : SubharmonicLimit g s) :
    SubharmonicLimit (fun z => max (f z) (g z)) s := by
  obtain ⟨p, hp, ha, hl⟩ := hf
  obtain ⟨q, k, b, l⟩ := hg
  exact ⟨fun n z => max (p n z) (q n z),
    fun n => (hp n).sup (k n),
    fun z hz _ _ h => max_le_max (ha z hz h) (b z hz h),
    fun z hz => (hl z hz).max (l z hz)⟩

theorem comp {φ : ℂ → ℂ} (hf : SubharmonicLimit f t) (hc : ContinuousOn φ s)
    (ha : AnalyticOnNhd ℂ φ (interior s)) (hm : MapsTo φ s t) :
    SubharmonicLimit (f ∘ φ) s := by
  obtain ⟨p, hp, h, hl⟩ := hf
  exact ⟨fun n => p n ∘ φ, fun n => (hp n).comp hc ha hm,
    fun z hz => h _ (hm hz), fun z hz => hl _ (hm hz)⟩

theorem upperSemicontinuousOn (hf : SubharmonicLimit f s) : UpperSemicontinuousOn f s := by
  obtain ⟨p, hp, ha, hl⟩ := hf
  intro z hz b hb
  obtain ⟨n, hn⟩ := ((hl z hz).eventually (gt_mem_nhds hb)).exists
  filter_upwards [((hp n).continuousOn z hz).tendsto.eventually (gt_mem_nhds hn),
    self_mem_nhdsWithin] with y h hy
  exact ((ha y hy).le_of_tendsto (hl y hy) n).trans_lt h

/-- Insert a continuous subharmonic function under a strict continuous majorant
imposed on a compact subset of the domain. -/
theorem sandwich (hf : SubharmonicLimit f s) (ht : IsCompact t) (hts : t ⊆ s) (hg : ContinuousOn g t)
    (h : ∀ z ∈ t, f z < g z) :
    ∃ u, Subharmonic u s ∧ (∀ z ∈ s, f z ≤ u z) ∧ ∀ z ∈ t, u z < g z := by
  obtain ⟨p, hp, ha, hl⟩ := hf
  have := isCompact_iff_compactSpace.mp ht
  obtain ⟨n, hn⟩ := isCompact_univ.elim_directed_cover (X := t)
    (fun n => {z | p n z < g z})
    (fun n => isOpen_lt ((hp n).continuousOn.mono hts).domRestrict hg.domRestrict)
    (fun z _ => mem_iUnion.mpr (((hl z (hts z.property)).eventually
      (gt_mem_nhds (h z z.property))).exists))
    (fun n m => ⟨max n m,
      fun z hz => (ha z (hts z.property) (le_max_left ..)).trans_lt hz,
      fun z hz => (ha z (hts z.property) (le_max_right ..)).trans_lt hz⟩)
  exact ⟨_, hp n, fun z hz => (ha z hz).le_of_tendsto (hl z hz) _,
    fun z hz => hn (mem_univ (⟨z,hz⟩ : t))⟩

theorem le_const (hf : SubharmonicLimit f s) (hs : IsCompact s) {a : ℝ}
    (h : ∀ z ∈ frontier s, f z ≤ a) : ∀ z ∈ s, f z ≤ a := by
  intro z hz
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  obtain ⟨u, hu, hlu, hlu'⟩ := hf.sandwich
    (hs.of_isClosed_subset isClosed_frontier hs.isClosed.frontier_subset)
    hs.isClosed.frontier_subset
    (continuousOn_const (c := b)) (fun x hx => (h x hx).trans_lt hb)
  exact (hlu z hz).trans (hu.le_const hs (fun x hx => (hlu' x hx).le) z hz)

open InnerProductSpace

theorem le_harmonic (hf : SubharmonicLimit f s) (hs : IsCompact s)
    (hg : ContinuousOn g s) (hi : HarmonicOnNhd g (interior s))
    (h : ∀ z ∈ frontier s, f z ≤ g z) : ∀ z ∈ s, f z ≤ g z := by
  have hf' := hf.add (of_subharmonic (Subharmonic.harmonic hg.neg hi.neg))
  intro z hz
  rw [← sub_nonpos]
  exact hf'.le_const hs (fun x hx => sub_nonpos.mpr (h x hx)) z hz

variable {c : ℂ} {r : ℝ}

theorem le_const_closedBall (hf : SubharmonicLimit f (closedBall c r)) (hr : 0 < r) {a : ℝ}
    (h : ∀ z ∈ sphere c r, f z ≤ a) : ∀ z ∈ closedBall c r, f z ≤ a := by
  apply hf.le_const (isCompact_closedBall ..)
  rwa [frontier_closedBall _ hr.ne']

theorem le_harmonic_closedBall (hf : SubharmonicLimit f (closedBall c r)) (hr : 0 < r)
    (hg : HarmonicContOnCl g (ball c r))
    (h : ∀ z ∈ sphere c r, f z ≤ g z) : ∀ z ∈ closedBall c r, f z ≤ g z := by
  apply hf.le_harmonic (isCompact_closedBall ..)
  · rw [← closure_ball _ hr.ne']; exact hg.2
  · rw [interior_closedBall _ hr.ne']; exact hg.1
  rwa [frontier_closedBall _ hr.ne']

theorem le_poisson (hf : SubharmonicLimit f (closedBall c r)) (hr : 0 < r)
    (hg : ContinuousOn g (sphere c r))
    (h : ∀ z ∈ sphere c r, f z ≤ g z) :
    ∀ z ∈ closedBall c r, f z ≤ poisson g c r z :=
  hf.le_harmonic_closedBall hr (poisson.harmonicContOnCl hg)
    (fun z hz => (h z hz).trans_eq (poisson.of_sphere hz).symm)

theorem psh (hf : SubharmonicLimit f s) (hc : ContinuousOn f s) : Subharmonic f s := by
  apply Subharmonic.of_le hc
  intro z r hr h
  have t := hc.mono (sphere_subset_closedBall.trans h)
  rw [← poisson.center t hr]
  exact (hf.mono h).le_poisson hr t (fun _ _ => le_rfl) z (mem_closedBall_self hr.le)

theorem le_analytic (hf : SubharmonicLimit f (closedBall c r)) (hr : 0 < r)
    {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F (closedBall c r))
    (h : ∀ z ∈ sphere c r, f z ≤ (F z).re) :
    ∀ z ∈ closedBall c r, f z ≤ (F z).re :=
  hf.le_harmonic (isCompact_closedBall ..)
    (Complex.continuous_re.comp_continuousOn hF.continuousOn)
    (fun z hz => (hF z (interior_subset hz)).harmonicAt_re)
    (by rwa [frontier_closedBall _ hr.ne'])

end SubharmonicLimit
end OAI.NumberTheory.Transcendence.Schanuel
