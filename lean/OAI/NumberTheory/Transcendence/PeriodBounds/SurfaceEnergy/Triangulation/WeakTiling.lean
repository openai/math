module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.DissectionTransfer
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Weak tilings; bands

*Arithmetic estimates* §C7 (6518), smooth triangulation.
We use tiles (triangles) with no compatibility requirements at this stage.
Glue admissible domains by dense partition.
Main construction here: a band between two smooth graphs.
* Positive gap on closed interval: stretch a square.
* Vertex with transverse graphs: use the gap as new real coordinate.

Sweep lemma: under `Screen`, the frontier is controlled by finitely many smooth graphs
in thin stripes to the right of a given vertical. Between consecutive graphs a full
band is occupied or none of it is. Thus we get tilings in these stripes.

Related work in MetricMesh etc..
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation

open Filter Set MetricMesh Topology
open scoped ContDiff

variable {S T ι : Type} [TopologicalSpace S] [TopologicalSpace T]

/-- Tiling a set by triangles with disjoint interiors. -/
structure Tiling (P : (ℂ → S) → Prop) (s : Set S) (t : ι → ℂ → S) : Prop where
  good (i) : P (t i)
  continuous (i) : ContinuousOn (t i) patch
  maps (i) : MapsTo (t i) (interior patch) s
  apart : Pairwise (Function.onFun Disjoint fun i => t i '' interior patch)
  cover {x} : x ∈ s → ∃ i, x ∈ t i '' patch

def Tileable (P : (ℂ → S) → Prop) (s : Set S) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (t : ι → ℂ → S), Tiling P s t

variable {P : (ℂ → S) → Prop} {Q : (ℂ → T) → Prop}
variable {s s' : Set S} {t : ι → ℂ → S}

lemma Tiling.closed_maps (h : Tiling P s t) (i : ι) : MapsTo (t i) patch (closure s) := by
  rw [← closure_interior_patch]
  exact (h.maps i).closure_of_continuousOn (by rw [closure_interior_patch]; exact h.continuous i)

lemma Tiling.closed_cover [Finite ι] [T2Space S] (h : Tiling P s t)
    {x} (hx : x ∈ closure s) : ∃ i, x ∈ t i '' patch := by
  have : closure s ⊆ ⋃ i, t i '' patch :=
    closure_minimal (fun _ ha => mem_iUnion.mpr (h.cover ha))
      (isClosed_iUnion_of_finite fun i => (isCompact_patch.image_of_continuousOn
        (h.continuous i)).isClosed)
  exact mem_iUnion.mp (this hx)

namespace Tileable

lemma dense [T2Space S] (h : Tileable P s)
    (hs : s ⊆ s') (hc : s' ⊆ closure s) : Tileable P s' := by
  obtain ⟨_, _, _, h⟩ := h
  exact ⟨_, inferInstance, _, { h with
    maps := fun i => (h.maps i).mono_right hs
    cover := fun hx => h.closed_cover (hc hx) }⟩

lemma image {f : S → T} (h : Tileable P s) (hf : ContinuousOn f (closure s))
    (hi : InjOn f s)
    (hq : ∀ a, P a → MapsTo a patch (closure s) → Q (f ∘ a)) :
    Tileable Q (f '' s) := by
  obtain ⟨_, _, t, ht⟩ := h
  refine ⟨_, inferInstance, fun i => f ∘ t i, fun i => hq _ (ht.good i) (ht.closed_maps i),
    fun i => hf.comp (ht.continuous i) (ht.closed_maps i),
    fun i => (mapsTo_image f s).comp (ht.maps i), ?_, ?_⟩
  · intro i j hij
    refine disjoint_left.mpr ?_
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact disjoint_left.mp (ht.apart hij) ⟨x,hx,rfl⟩ ⟨y,hy,hi (ht.maps j hy) (ht.maps i hx) he⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,y,hy,rfl⟩ := ht.cover hx
    exact ⟨i,y,hy,rfl⟩

lemma single {p : ℂ → S} (h : P p) (hc : ContinuousOn p patch)
    (hm : MapsTo p (interior patch) s)
    (hs : s ⊆ p '' patch) : Tileable P s :=
  ⟨Unit, inferInstance, fun _ => p, fun _ => h, fun _ => hc, fun _ => hm,
    (fun {_ _} h => (h (Subsingleton.elim ..)).elim), fun hx => ⟨(), hs hx⟩⟩

lemma iUnion [Finite ι] {A : ι → Set S}
    (hd : Pairwise (Function.onFun Disjoint A)) (h : ∀ i, Tileable P (A i)) :
    Tileable P (⋃ i, A i) := by
  choose J hj t ht using h
  refine ⟨Σ i, J i, inferInstance, fun ij => t ij.1 ij.2, fun ij => (ht _).good _,
    fun ij => (ht _).continuous _, fun ij => ((ht _).maps _).mono_right (subset_iUnion _ _),
    ?_, ?_⟩
  · rintro ⟨i,j⟩ ⟨k,l⟩ hne
    by_cases e : i = k
    · subst k
      exact (ht i).apart (by rintro rfl; exact hne rfl)
    · exact (hd e).mono ((ht i).maps j).image_subset ((ht k).maps l).image_subset
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj'⟩ := (ht i).cover hi
    exact ⟨⟨i,j⟩, hj'⟩

lemma union (hs : Tileable P s) (hs' : Tileable P s') (hd : Disjoint s s') :
    Tileable P (s ∪ s') := by
  convert iUnion (P := P) (A := fun b : Bool => cond b s s') ?_ ?_ using 1
  · ext; simp [or_comm]
  · rintro (_|_) (_|_) h
    exacts [(h rfl).elim, hd.symm, hd, (h rfl).elim]
  · rintro (_|_)
    exacts [hs', hs]

lemma empty : Tileable P ∅ := by
  simpa using iUnion (P := P) (ι := Empty) (A := fun _ => ∅)
    (fun {i} => nomatch i) (fun i => nomatch i)

end Tileable

def Sound (f : ℂ → ℂ) (z : ℂ) : Prop := ∃ s, Signed s f z

namespace Sound

variable {f g : ℂ → ℂ} {z : ℂ}

lemma smooth (h : Sound f z) : ContDiffAt ℝ ∞ f z := h.choose_spec.smooth
lemma regular (h : Sound f z) : (fderiv ℝ f z).det ≠ 0 := h.choose_spec.regular

lemma comp (hg : Sound g (f z)) (hf : Sound f z) : Sound (g ∘ f) z :=
  ⟨_, hg.choose_spec.comp hf.choose_spec⟩

lemma mk (hf : ContDiffAt ℝ ∞ f z) (hne : (fderiv ℝ f z).det ≠ 0) : Sound f z :=
  ⟨_, hf, mul_self_pos.mpr hne⟩

lemma of_left (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g (f z))
    (hl : g ∘ f =ᶠ[𝓝 z] id) : Sound f z := by
  have hd := hl.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z (hg.differentiableAt (by simp)) (hf.differentiableAt (by simp)),
    fderiv_id] at hd
  apply mk hf
  refine right_ne_zero_of_mul (a := (fderiv ℝ g (f z)).det) ?_
  rw [← show ∀ a b : ℂ →L[ℝ] ℂ, (a.comp b).det = a.det * b.det
    from fun a b => LinearMap.det_comp _ _, hd]
  change (LinearMap.id : ℂ →ₗ[ℝ] ℂ).det ≠ 0
  simp

end Sound

/-- Smooth and regular embedding data (when K compact). -/
structure Sturdy (K : Set ℂ) (f : ℂ → ℂ) : Prop where
  sound {z} : z ∈ K → Sound f z
  inj : InjOn f K

namespace Sturdy

variable {K L : Set ℂ} {f g : ℂ → ℂ}

lemma continuous (h : Sturdy K f) : ContinuousOn f K :=
  fun _ hz => (h.sound hz).smooth.continuousAt.continuousWithinAt

lemma mono (h : Sturdy K f) (h' : L ⊆ K) : Sturdy L f :=
  ⟨fun {_} hz => h.sound (h' hz), h.inj.mono h'⟩

lemma comp (hg : Sturdy L g) (hf : Sturdy K f) (hm : MapsTo f K L) : Sturdy K (g ∘ f) :=
  ⟨fun {_} hz => (hg.sound (hm hz)).comp (hf.sound hz), hg.inj.comp hf.inj hm⟩

lemma of_left (g : ℂ → ℂ) (h : ∀ z ∈ K, ContDiffAt ℝ ∞ f z ∧
    ContDiffAt ℝ ∞ g (f z) ∧ ∀ᶠ x in 𝓝 z, g (f x) = x) : Sturdy K f :=
  ⟨fun {z} hz => .of_left (h z hz).1 (h z hz).2.1 (h z hz).2.2,
    (show LeftInvOn g f K from fun z hz => (h z hz).2.2.self_of_nhds).injOn⟩

lemma total (g : ℂ → ℂ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hl : ∀ z, g (f z) = z) : Sturdy K f :=
  of_left g fun _ _ => ⟨hf.contDiffAt, hg.contDiffAt, Eventually.of_forall hl⟩

lemma id : Sturdy K id :=
  total _root_.id contDiff_id contDiff_id fun _ => rfl

end Sturdy

local notation "T" => Tileable (Sturdy patch)

lemma Tileable.transport {A B : Set ℂ} {f : ℂ → ℂ}
    (h : T A) (hf : Sturdy (closure A) f) (he : f '' A = B) : T B :=
  he ▸ h.image hf.continuous (hf.inj.mono subset_closure)
    (fun _ hp hm => hf.comp hp hm)

lemma tileable_patch : T (interior patch) :=
  Tileable.single Sturdy.id continuousOn_id (mapsTo_id _) (by simpa using interior_subset)

def band (f g : ℝ → ℝ) (a b : ℝ) : Set ℂ :=
  {z | z.re ∈ Ioo a b ∧ z.im ∈ Ioo (f z.re) (g z.re)}

private lemma tileable_square : T (band 0 1 0 1) := by
  let f (z : ℂ) : ℂ := ⟨1,1⟩ - z
  have h : ∀ z, f (f z) = z := by simp [f]
  have hh : ContDiff ℝ ∞ f := by unfold f; fun_prop
  refine (tileable_patch.union (tileable_patch.transport (.total f hh hh h) rfl) ?_).dense ?_ ?_
  · refine disjoint_right.mpr ?_
    rintro _ ⟨z,hz,rfl⟩ hz'
    rw [mem_interior_patch] at hz hz'
    linarith [show 1-z.re + (1-z.im) < 1 from hz'.2.2]
  · refine union_subset ?_ ?_
    · intro z hz
      rw [mem_interior_patch] at hz
      exact ⟨⟨hz.1, by linarith⟩, hz.2.1, show z.im < 1 by linarith⟩
    · rintro _ ⟨z,hz,rfl⟩
      rw [mem_interior_patch] at hz
      change (0 < 1 - z.re ∧ 1 - z.re < 1) ∧ 0 < 1 - z.im ∧ 1 - z.im < 1
      constructor <;> constructor <;> linarith
  · rintro z ⟨⟨hx,hx'⟩,hy,hy'⟩
    change 0 < z.im at hy
    change z.im < 1 at hy'
    rw [closure_union, closure_interior_patch]
    rcases le_or_gt (z.re + z.im) 1 with hl | hl
    · exact .inl ⟨hx.le, hy.le, hl⟩
    · refine .inr (subset_closure ⟨f z, mem_interior_patch.mpr ?_, h z⟩)
      change 0 < 1 - z.re ∧ 0 < 1 - z.im ∧ 1 - z.re + (1 - z.im) < 1
      exact ⟨by linarith, by linarith, by linarith⟩

lemma smooth_pair {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → ℝ} {x : X} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun z => Complex.mk (f z) (g z)) x :=
  Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp _ (hf.prodMk hg)

namespace Band

variable {f g : ℝ → ℝ} {a b : ℝ}

lemma range {z : ℂ} (hz : z ∈ closure (band f g a b)) : z.re ∈ Icc a b :=
  closure_minimal (t := Complex.re ⁻¹' Icc a b) (fun _ hw => Ioo_subset_Icc_self hw.1)
    (isClosed_Icc.preimage Complex.continuous_re) hz

private lemma mix (hab : a < b) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    a + (b-a)*t ∈ Ioo a b :=
  ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩

private lemma unmix (hab : a < b) {x : ℝ} (hx : x ∈ Ioo a b) :
    (x-a)/(b-a) ∈ Ioo (0:ℝ) 1 :=
  ⟨div_pos (sub_pos.mpr hx.1) (sub_pos.mpr hab),
    (div_lt_one (sub_pos.mpr hab)).mpr (by linarith [hx.2])⟩

private lemma rectangle (hab : a < b) : T (band 0 1 a b) := by
  have hb := sub_pos.mpr hab
  let F (z : ℂ) : ℂ := ⟨a + (b-a)*z.re, z.im⟩
  let G (z : ℂ) : ℂ := ⟨(z.re-a)/(b-a), z.im⟩
  refine tileable_square.transport (f := F) (.of_left G fun z _ => ?_) ?_
  · have hr := Complex.reCLM.contDiff (n := ∞)
    have hi := Complex.imCLM.contDiff (n := ∞)
    refine ⟨smooth_pair (contDiffAt_const.add (contDiffAt_const.mul hr.contDiffAt)) hi.contDiffAt,
      smooth_pair ((hr.contDiffAt.sub contDiffAt_const).div_const _) hi.contDiffAt, ?_⟩
    exact Eventually.of_forall fun x => Complex.ext
      (show (a + (b-a)*x.re - a)/(b-a) = x.re by field_simp; ring) rfl
  · refine Subset.antisymm (image_subset_iff.mpr ?_) ?_
    · intro z hz
      exact ⟨mix hab hz.1, hz.2⟩
    · intro z hz
      exact ⟨G z, ⟨unmix hab hz.1, hz.2⟩, Complex.ext
        (show a + (b-a)*((z.re-a)/(b-a)) = z.re by field_simp; ring) rfl⟩

lemma positive (hf : ∀ x ∈ Icc a b, ContDiffAt ℝ ∞ f x)
    (hg : ∀ x ∈ Icc a b, ContDiffAt ℝ ∞ g x) (hab : a < b)
    (hp : ∀ x ∈ Icc a b, f x < g x) : T (band f g a b) := by
  let F (z : ℂ) : ℂ := ⟨z.re, f z.re + (g z.re - f z.re)*z.im⟩
  let G (z : ℂ) : ℂ := ⟨z.re, (z.im-f z.re)/(g z.re-f z.re)⟩
  have hr := Complex.reCLM.contDiff (n := ∞)
  have hi := Complex.imCLM.contDiff (n := ∞)
  refine (rectangle hab).transport (f := F) (.of_left G fun z hz => ?_) ?_
  · have hx := range hz
    have l := hf _ hx
    have h := (hg _ hx).sub l
    have hn := (sub_pos.mpr (hp _ hx)).ne'
    refine ⟨smooth_pair hr.contDiffAt
        ((l.comp (g := f) z hr.contDiffAt).add
          ((h.comp (g := g - f) z hr.contDiffAt).mul hi.contDiffAt)),
      smooth_pair hr.contDiffAt ((hi.contDiffAt.sub (l.comp (g := f) (F z) hr.contDiffAt)).div
        (h.comp (g := g - f) (F z) hr.contDiffAt) hn), ?_⟩
    filter_upwards [(h.comp (g := g - f) z hr.contDiffAt).continuousAt.eventually_ne hn] with w hw
    change g w.re - f w.re ≠ 0 at hw
    refine Complex.ext rfl ?_
    dsimp only [F,G]
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hw]
  · refine Subset.antisymm (image_subset_iff.mpr ?_) ?_
    · intro z hz
      exact ⟨hz.1, mix (hp _ (Ioo_subset_Icc_self hz.1)) hz.2⟩
    · intro z hz
      have hpz := hp _ (Ioo_subset_Icc_self hz.1)
      refine ⟨G z, ⟨hz.1, unmix hpz hz.2⟩, Complex.ext rfl ?_⟩
      dsimp only [F,G]
      rw [mul_div_cancel₀ _ (sub_pos.mpr hpz).ne', add_sub_cancel]

end Band

lemma chart_of_deriv {f : ℝ → ℝ} {a : ℝ}
    (h : ContDiffAt ℝ ∞ f a) (hn : deriv f a ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℝ ℝ, ⇑e = f ∧ a ∈ e.source := by
  let L := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hn)
  have hd : HasFDerivAt f (L : ℝ →L[ℝ] ℝ) a :=
    (h.differentiableAt (by simp)).hasDerivAt.hasFDerivAt
  exact ⟨h.toOpenPartialHomeomorph f hd (by simp), rfl, h.mem_toOpenPartialHomeomorph_source hd _⟩

lemma smooth_chart_symm (e : OpenPartialHomeomorph ℝ ℝ) {a} (ha : a ∈ e.source)
    (h : ContDiffAt ℝ ∞ e a) (hn : deriv e a ≠ 0) : ContDiffAt ℝ ∞ e.symm (e a) :=
  e.contDiffAt_symm_deriv hn (e.map_source ha)
    (by rw [e.left_inv ha]; exact (h.differentiableAt (by simp)).hasDerivAt)
    (by rwa [e.left_inv ha])

namespace Band

variable {f g : ℝ → ℝ} {a b : ℝ}

private lemma cone (hb : 0 < b) : T (band 0 id 0 b) := by
  let F (z : ℂ) : ℂ := ⟨b*(1-z.re), b*z.im⟩
  let G (z : ℂ) : ℂ := ⟨1-z.re/b, z.im/b⟩
  have hr := Complex.reCLM.contDiff (n := ∞)
  have hi := Complex.imCLM.contDiff (n := ∞)
  refine tileable_patch.transport (f := F) (.of_left G fun z _ => ?_) ?_
  · refine ⟨smooth_pair (contDiffAt_const.mul (contDiffAt_const.sub hr.contDiffAt))
        (contDiffAt_const.mul hi.contDiffAt),
      smooth_pair (contDiffAt_const.sub (hr.contDiffAt.div_const _)) (hi.contDiffAt.div_const _),
      Eventually.of_forall fun x => ?_⟩
    apply Complex.ext <;> dsimp [F,G] <;> field_simp; ring
  · refine Subset.antisymm (image_subset_iff.mpr ?_) ?_
    · intro z hz
      rw [mem_interior_patch] at hz
      exact ⟨⟨mul_pos hb (by linarith), show b*(1-z.re) < b by nlinarith⟩,
        mul_pos hb hz.2.1, mul_lt_mul_of_pos_left (by linarith) hb⟩
    · rintro z ⟨⟨hx,hx'⟩,hy,hy'⟩
      refine ⟨G z, mem_interior_patch.mpr ⟨sub_pos.mpr ((div_lt_one hb).mpr hx'),
        div_pos hy hb, ?_⟩, ?_⟩
      · dsimp [G]
        linarith [div_lt_div_of_pos_right (show z.im < z.re from hy') hb]
      · apply Complex.ext <;> dsimp [F,G] <;> field_simp; ring

/-- Wedge with gap giving a good coordinate. -/
private lemma wedge (e : OpenPartialHomeomorph ℝ ℝ)
    (he : ⇑e = g - f) (hab : a < b) (ha : e a = 0) (hb : 0 < e b)
    (hs : Icc a b ⊆ e.source)
    (hf : ∀ x ∈ Icc a b, ContDiffAt ℝ ∞ f x)
    (h : ∀ x ∈ Icc a b, ContDiffAt ℝ ∞ e x) (hn : ∀ x ∈ Icc a b, deriv e x ≠ 0) :
    T (band f g a b) := by
  let F (z : ℂ) : ℂ := ⟨e.symm z.re, f (e.symm z.re) + z.im⟩
  let G (z : ℂ) : ℂ := ⟨e z.re, z.im - f z.re⟩
  have hr := Complex.reCLM.contDiff (n := ∞)
  have hi := Complex.imCLM.contDiff (n := ∞)
  have hc := e.continuousOn.mono hs
  refine (cone hb).transport (f := F) (.of_left G fun z hz => ?_) ?_
  · obtain ⟨x,hx,hxz⟩ := intermediate_value_Icc hab.le hc (show z.re ∈ _ by rw [ha]; exact range hz)
    have hz' : z.re ∈ e.target := hxz ▸ e.map_source (hs hx)
    have hel : ContDiffAt ℝ ∞ e.symm z.re := hxz ▸ smooth_chart_symm e (hs hx) (h _ hx) (hn _ hx)
    have hxl : e.symm z.re ∈ Icc a b := by rwa [← hxz, e.left_inv (hs hx)]
    have hel' := hel.comp z (f := Complex.re) hr.contDiffAt
    refine ⟨smooth_pair hel' (((hf _ hxl).comp z hel').add hi.contDiffAt),
      smooth_pair ((h (F z).re hxl).comp (F z) hr.contDiffAt)
        (hi.contDiffAt.sub ((hf (F z).re hxl).comp (F z) hr.contDiffAt)), ?_⟩
    filter_upwards [Complex.continuous_re.continuousAt.eventually
      (e.eventually_right_inverse hz')] with w hw
    exact Complex.ext hw (add_sub_cancel_left _ _)
  · refine Subset.antisymm (image_subset_iff.mpr ?_) ?_
    · intro z hz
      obtain ⟨x,hx,hxz⟩ := intermediate_value_Ioo hab.le hc (show z.re ∈ _ by rw [ha]; exact hz.1)
      change e.symm z.re ∈ Ioo a b ∧ f (e.symm z.re) + z.im ∈ Ioo (f (e.symm z.re)) (g (e.symm z.re))
      rw [← hxz, e.left_inv (hs (Ioo_subset_Icc_self hx))]
      rw [he, Pi.sub_apply] at hxz
      exact ⟨hx, lt_add_of_pos_right _ hz.2.1, by linarith [show z.im < z.re from hz.2.2]⟩
    · intro z hz
      have hm := hc.strictMonoOn_of_injOn_Icc hab.le (by rw [ha]; exact hb.le) (e.injOn.mono hs)
      have hx := Ioo_subset_Icc_self hz.1
      refine ⟨G z, ⟨⟨?_, hm hx (right_mem_Icc.mpr hab.le) hz.1.2⟩, sub_pos.mpr hz.2.1, ?_⟩,
        Complex.ext (e.left_inv (hs hx)) ?_⟩
      · change 0 < e z.re
        rw [← ha]
        exact hm (left_mem_Icc.mpr hab.le) hx hz.1.1
      · change _ < e z.re
        rw [he, Pi.sub_apply]
        exact sub_lt_sub_right hz.2.2 _
      · dsimp only [F,G]
        rw [e.left_inv (hs hx), add_sub_cancel]

lemma stretch {P : ℝ → Prop} (h : ∀ᶠ x in 𝓝[>] a, P x) :
    ∀ᶠ b in 𝓝[>] a, ∀ x ∈ Ioc a b, P x := by
  obtain ⟨t, ht, ht'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  filter_upwards [Ioc_mem_nhdsGT ht] with b hb x hx
  exact ht' ⟨hx.1, hx.2.trans hb.2⟩

lemma stretch' {P : ℝ → Prop} (h : ∀ᶠ x in 𝓝 a, P x) :
    ∀ᶠ b in 𝓝[>] a, ∀ x ∈ Icc a b, P x := by
  filter_upwards [stretch (h.filter_mono nhdsWithin_le_nhds)] with b hb x hx
  rcases hx.1.eq_or_lt with rfl|hl
  · exact h.self_of_nhds
  · exact hb x ⟨hl, hx.2⟩

/-- Tiling a short band. -/
lemma tileable (hf : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ f x)
    (hg : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ g x)
    (hp : ∀ᶠ x in 𝓝[>] a, f x < g x)
    (hne : f a = g a → deriv f a ≠ deriv g a) :
    ∀ᶠ b in 𝓝[>] a, T (band f g a b) := by
  have F := hf.self_of_nhds
  have G := hg.self_of_nhds
  have hle := le_of_tendsto_of_tendsto
    (F.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (G.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hp.mono fun _ h => h.le)
  rcases hle.lt_or_eq with hl | he
  · filter_upwards [stretch' hf, stretch' hg, self_mem_nhdsWithin,
      stretch' (F.continuousAt.eventually_lt G.continuousAt hl)] with b u v hb p
    exact positive u v hb p
  have hd : deriv (g - f) a ≠ 0 := by
    rw [deriv_sub (G.differentiableAt (by simp)) (F.differentiableAt (by simp))]
    exact sub_ne_zero.mpr (hne he).symm
  have h := G.sub F
  obtain ⟨e, eqn, ha⟩ := chart_of_deriv h hd
  filter_upwards [stretch' hf, stretch' hg, self_mem_nhdsWithin, hp,
    stretch' ((h.derivWithin (m := ∞) (by simp)).continuousAt.eventually_ne hd),
    stretch' (show ∀ᶠ x in 𝓝 a, x ∈ e.source from e.open_source.mem_nhds ha)]
    with b u v hb p hn hs
  refine wedge e eqn hb ?_ ?_ (fun _ hx => hs _ hx) u ?_ ?_ <;> rw [eqn]
  · exact sub_eq_zero.mpr he.symm
  · exact sub_pos.mpr p
  · exact fun x hx => (v x hx).sub (u x hx)
  · exact hn

lemma preconnected (hf : ContinuousOn f (Ioo a b)) (hg : ContinuousOn g (Ioo a b))
    (hp : ∀ x ∈ Ioo a b, f x < g x) : IsPreconnected (band f g a b) := by
  let F (p : ℝ × ℝ) : ℂ := ⟨p.1, f p.1 + (g p.1-f p.1)*p.2⟩
  have : band f g a b = F '' (Ioo a b ×ˢ Ioo 0 1) := by
    apply Subset.antisymm
    · intro z hz
      have hx := hp z.re hz.1
      refine ⟨(z.re,_), ⟨hz.1, unmix hx hz.2⟩, Complex.ext rfl ?_⟩
      dsimp only [F]
      rw [mul_div_cancel₀ _ (sub_pos.mpr hx).ne', add_sub_cancel]
    · exact image_subset_iff.mpr fun p h => ⟨h.1, mix (hp p.1 h.1) h.2⟩
  rw [this]
  refine (isPreconnected_Ioo.prod isPreconnected_Ioo).image F
    (Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      (continuousOn_fst.prodMk (g := fun p ↦ f p.1 + (g p.1-f p.1)*p.2) ?_))
  exact (hf.comp continuousOn_fst (fun _ h => h.1)).add
    (((hg.sub hf).comp continuousOn_fst (fun _ h => h.1)).mul continuousOn_snd)

end Band

def stripe (a b : ℝ) (U : Set ℂ) : Set ℂ :=
  Complex.re ⁻¹' Ioo a b ∩ U

/-- Frontier control for right-hand stripes. -/
structure Screen (U : Set ℂ) (a : ℝ) (G : Set (ℝ → ℝ)) : Prop where
  finite : G.Finite
  smooth {f} : f ∈ G → ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ f x
  avoid {f} : f ∈ G → ∀ᶠ x in 𝓝[>] a, Complex.mk x (f x) ∉ U
  walls : ∀ᶠ x in 𝓝[>] a, ∀ y, Complex.mk x y ∈ frontier U → ∃ f ∈ G, f x = y
  bounds : ∀ᶠ x in 𝓝[>] a, ∀ y, Complex.mk x y ∈ U → ∃ f ∈ G, ∃ g ∈ G, y ∈ Ioo (f x) (g x)
  angle {f g} : f ∈ G → g ∈ G → f ≠ g → f a = g a → deriv f a = deriv g a →
    ∀ᶠ x in 𝓝[>] a, f x ≤ g x → ∃ y ∈ Ioo (f x) (g x), Complex.mk x y ∉ U

namespace Screen

variable {U : Set ℂ} {a : ℝ} {G : Set (ℝ → ℝ)} {f g : ℝ → ℝ}

lemma separate (h : Screen U a G) (hf : f ∈ G) (hg : g ∈ G) (hne : f ≠ g) :
    ∀ᶠ x in 𝓝[>] a, f x ≠ g x := by
  have df := (h.smooth hf).self_of_nhds.differentiableAt (by simp)
  have dg := (h.smooth hg).self_of_nhds.differentiableAt (by simp)
  by_cases e : f a = g a
  swap
  · exact ((df.continuousAt.ne_iff_eventually_ne dg.continuousAt).mp e).filter_mono
      nhdsWithin_le_nhds
  by_cases d : deriv f a = deriv g a
  · filter_upwards [h.angle hf hg hne e d] with x hx he
    obtain ⟨y, ⟨hl,hr⟩, _⟩ := hx he.le
    exact (hl.trans hr).ne he
  filter_upwards [((df.hasDerivAt.sub dg.hasDerivAt).eventually_ne (c := 0) (sub_ne_zero.mpr d)
    ).filter_mono (nhdsGT_le_nhdsNE _)] with x hx
  exact sub_ne_zero.mp hx

private lemma usable (h : Screen U a G) (hf : f ∈ G) (hg : g ∈ G) :
    ∀ᶠ b in 𝓝[>] a, a < b → (∀ x ∈ Ioo a b, f x < g x) → band f g a b ⊆ U →
      T (band f g a b) := by
  by_cases hp : ∀ᶠ x in 𝓝[>] a, f x < g x
  swap
  · exact Eventually.of_forall fun b hb p => (hp (by
      filter_upwards [Ioo_mem_nhdsGT hb] with x hx using p x hx)).elim
  by_cases e : f a = g a → deriv f a ≠ deriv g a
  · exact (Band.tileable (h.smooth hf) (h.smooth hg) hp e).mono fun _ ht _ _ _ => ht
  push Not at e
  have hne : f ≠ g := by
    obtain ⟨x,hx⟩ := hp.exists
    rintro rfl
    exact hx.false
  refine Eventually.of_forall fun b hb p sub => False.elim ?_
  obtain ⟨x,hx,ha⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hb)).and
    (h.angle hf hg hne e.1 e.2)).exists
  obtain ⟨y,hy,hy'⟩ := ha (p x hx).le
  exact hy' (sub ⟨hx,hy⟩)

private def gaps (U : Set ℂ) (G : Set (ℝ → ℝ)) (a b : ℝ) :=
  {p : G × G | (∀ x ∈ Ioo a b, p.1.val x < p.2.val x) ∧ band p.1 p.2 a b ⊆ U}

private lemma incident (fin : G.Finite) {b : ℝ} (hU : IsOpen U)
    (hc : ∀ f ∈ G, ContinuousOn f (Ioo a b))
    (sep : ∀ x ∈ Ioo a b, ∀ f ∈ G, ∀ g ∈ G, f x = g x → f = g)
    (walls : ∀ x ∈ Ioo a b, ∀ y, Complex.mk x y ∈ frontier U → ∃ f ∈ G, f x = y)
    {z : ℂ} (hx : z.re ∈ Ioo a b) (hz : z ∈ U)
    (avoid : ∀ f ∈ G, Complex.mk z.re (f z.re) ∉ U)
    (bounds : ∃ f ∈ G, ∃ g ∈ G, z.im ∈ Ioo (f z.re) (g z.re)) :
    ∃! p : gaps U G a b, z ∈ band p.val.1 p.val.2 a b := by
  obtain ⟨l,hl,u,hu,hlu⟩ := bounds
  obtain ⟨f,⟨hf,fl⟩,m⟩ := exists_max_image {f ∈ G | f z.re < z.im} (· z.re)
    (fin.sep _) ⟨l,hl,hlu.1⟩
  obtain ⟨g,⟨hg,gl⟩,n⟩ := exists_min_image {g ∈ G | z.im < g z.re} (· z.re)
    (fin.sep _) ⟨u,hu,hlu.2⟩
  have prop {x y : ℝ} {i j : ℝ → ℝ} (px : x ∈ Ioo a b) (py : y ∈ Ioo a b)
      (hi : i ∈ G) (hj : j ∈ G) (lt : i x < j x) : i y < j y := by
    by_contra! e
    obtain ⟨w,hw,he⟩ := isPreconnected_Ioo.intermediate_value₂ px py (hc _ hi) (hc _ hj) lt.le e
    obtain rfl := sep _ hw _ hi _ hj he
    exact lt.false
  have p : ∀ x ∈ Ioo a b, f x < g x := fun x h => prop hx h hf hg (fl.trans gl)
  refine ⟨⟨(⟨f,hf⟩,⟨g,hg⟩), p, ?_⟩, ⟨hx,fl,gl⟩, ?_⟩
  · refine (Band.preconnected (hc _ hf) (hc _ hg) p).subset_of_closure_inter_subset hU
      ⟨z,⟨hx,fl,gl⟩,hz⟩ ?_
    rintro w ⟨hw,hy,ll,rr⟩
    by_contra e
    obtain ⟨i,hi,he⟩ := walls w.re hy w.im (show w ∈ frontier U by
      rw [hU.frontier_eq]; exact ⟨hw,e⟩)
    rw [← he] at ll rr
    rcases lt_trichotomy (i z.re) z.im with h|h|h
    · exact (prop hy hx hf hi ll).not_ge (m _ ⟨hi,h⟩)
    · exact avoid i hi (by rw [h]; exact hz)
    · exact (prop hy hx hi hg rr).not_ge (n _ ⟨hi,h⟩)
  · rintro ⟨⟨⟨i,hi⟩,⟨j,hj⟩⟩,_,sub⟩ ⟨_,il,jr⟩
    refine Subtype.ext (Prod.ext (Subtype.ext (sep _ hx i hi f hf ?_))
      (Subtype.ext (sep _ hx j hj g hg ?_)))
    · exact (m _ ⟨hi,il⟩).eq_or_lt.resolve_right
        (fun h => avoid f hf (sub ⟨hx,h,fl.trans jr⟩))
    · exact ((n _ ⟨hj,jr⟩).eq_or_lt.resolve_right
        (fun h => avoid g hg (sub ⟨hx,il.trans gl,h⟩))).symm

/-- Tiling in sufficiently thin right-hand stripes. -/
lemma tileable (h : Screen U a G) (hU : IsOpen U) :
    ∀ᶠ b in 𝓝[>] a, T (stripe a b U) := by
  have sep : ∀ᶠ x in 𝓝[>] a, ∀ f ∈ G, ∀ g ∈ G, f x = g x → f = g := by
    refine (eventually_all_finite h.finite).mpr fun f hf =>
      (eventually_all_finite h.finite).mpr fun g hg => ?_
    by_cases e : f = g
    · exact Eventually.of_forall fun _ _ => e
    exact (h.separate hf hg e).mono fun _ hn he => (hn he).elim
  filter_upwards [self_mem_nhdsWithin, Band.stretch sep, Band.stretch h.walls,
    Band.stretch h.bounds, Band.stretch ((eventually_all_finite h.finite).mpr
      (fun _ => h.avoid)), Band.stretch' ((eventually_all_finite h.finite).mpr
      (fun _ => h.smooth)), (eventually_all_finite h.finite).mpr
      (fun f hf => (eventually_all_finite h.finite).mpr (fun g hg => h.usable hf hg))]
    with b hb S W B A C H
  let F (p : gaps U G a b) := band p.val.1 p.val.2 a b
  have sub (p : gaps U G a b) : F p ⊆ stripe a b U := fun _ hz => ⟨hz.1, p.property.2 hz⟩
  have inc (z) (hz : z ∈ stripe a b U) : ∃! p, z ∈ F p :=
    incident h.finite hU (fun f hf _ hx =>
        (C _ (Ioo_subset_Icc_self hx) f hf).continuousAt.continuousWithinAt)
      (fun _ hx => S _ (Ioo_subset_Ioc_self hx)) (fun _ hx => W _ (Ioo_subset_Ioc_self hx))
      hz.1 hz.2 (A _ (Ioo_subset_Ioc_self hz.1)) (B _ (Ioo_subset_Ioc_self hz.1) z.im hz.2)
  have : stripe a b U = ⋃ p, F p :=
    Subset.antisymm (fun z hz => mem_iUnion.mpr (inc z hz).exists) (iUnion_subset sub)
  rw [this]
  let := h.finite.fintype
  exact Tileable.iUnion (fun {p _} hne => disjoint_left.mpr fun {z} hp hq =>
    hne ((inc z (sub p hp)).unique hp hq)) fun p =>
    H _ p.val.1.property _ p.val.2.property hb p.property.1 p.property.2

end Screen

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation
