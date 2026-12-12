module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.FrameCalculus
public import Mathlib.Analysis.Meromorphic.Order

/-!
# Meromorphic sections and orders
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
variable [IsSurface S] {f g h : S → ℂ} {x : S}

/-- Preferred chart coordinate at x. -/
def ch (x : S) : S → ℂ := (Tile.here x).symm

lemma chart (x : S) : Coord (ch x) x :=
  coords _ (Tile.mem_here x)

/-- Some inverse chart of h, recentered at x. -/
def zoom (h : S → ℂ) (x : S) : Tile S :=
  haveI : Nonempty (Tile S) := ⟨Tile.here x⟩
  Classical.epsilon fun c => x ∈ c.target ∧ ⇑c.symm = delta h x

namespace Coord

lemma target (hh : Coord h x) : x ∈ (zoom h x).target :=
  (Classical.epsilon_spec hh.center.tile).1

lemma coord_zoom (hh : Coord h x) : ⇑(zoom h x).symm = delta h x :=
  (Classical.epsilon_spec hh.center.tile).2

lemma zero (hh : Coord h x) : zoom h x 0 = x := by
  simpa only [hh.coord_zoom, delta_self] using (zoom h x).right_inv hh.target

lemma source (hh : Coord h x) : 0 ∈ (zoom h x).source := by
  simpa only [hh.coord_zoom, delta_self] using (zoom h x).map_target hh.target

lemma map_zoom (hh : Coord h x) : map (zoom h x) (𝓝 0) = 𝓝 x := by
  rw [(zoom h x).map_nhds_eq hh.source, hh.zero]

lemma map_zoom_punct (hh : Coord h x) : map (zoom h x) (𝓝[≠] 0) = 𝓝[≠] x := by
  rw [map_punct _ hh.source, hh.zero]

lemma across (hh : Coord h x) : Tendsto (zoom h x) (𝓝 0) (𝓝 x) :=
  hh.map_zoom.le

lemma across' (hh : Coord h x) : Tendsto (zoom h x) (𝓝[≠] 0) (𝓝[≠] x) :=
  hh.map_zoom_punct.le

omit [IsSurface S] in
lemma toward (hh : Coord h x) : Tendsto (delta h x) (𝓝 x) (𝓝 0) := by
  simpa using hh.center.1.continuousAt.tendsto

lemma right (hh : Coord h x) : ∀ᶠ y in 𝓝 x, zoom h x (delta h x y) = y := by
  rw [← hh.coord_zoom]
  exact (zoom h x).eventually_right_inverse hh.target

lemma left (hh : Coord h x) : ∀ᶠ z in 𝓝 0, delta h x (zoom h x z) = z := by
  rw [← hh.coord_zoom]
  exact (zoom h x).eventually_left_inverse hh.source

omit [IsSurface S] in
lemma dz (hh : Coord h x) : ∀ᶠ y in 𝓝[≠] x, delta h x y ≠ 0 :=
  hh.ev_ne.mono fun _ hy => sub_ne_zero.mpr hy

lemma read (hh : Coord h x) : HolAt f x ↔ AnalyticAt ℂ (f ∘ zoom h x) 0 := by
  rw [← read_hol _ hh.source, hh.zero]

lemma deriv_eq (hh : Coord h x) (hf : HolAt f x) :
    deriv (f ∘ zoom h x) 0 = dh f x / dh h x := by
  simpa [hh.coord_zoom] using (dh_read' _ hh.target hf).symm

end Coord

namespace Line

variable {s t e : S → ℂ} {a b : S → ℂ} {i j k : ℤ} {L M : Line S}

lemma read_reg (hh : Coord h x) (he : L.Frame e x) :
    L.Regular s x ↔ AnalyticAt ℂ ((s / e) ∘ zoom h x) 0 :=
  he.reg_iff.trans hh.read

/-- Meromorphic at x (ignoring value at x). -/
def Mero (L : Line S) (s : S → ℂ) (x : S) : Prop :=
  MeromorphicAt ((s / L.basis x) ∘ zoom (ch x) x) 0

/-- Order at x. -/
def ord (L : Line S) (s : S → ℂ) (x : S) : WithTop ℤ :=
  meromorphicOrderAt ((s / L.basis x) ∘ zoom (ch x) x) 0

/-- Germ of order at least k. -/
structure Low (L : Line S) (s : S → ℂ) (x : S) (k : ℤ) : Prop where
  mero : L.Mero s x
  le : k ≤ L.ord s x

/-- Germ of order k. -/
structure Step (L : Line S) (s : S → ℂ) (x : S) (k : ℤ) : Prop where
  mero : L.Mero s x
  ord : L.ord s x = k

/-- Regular up to value at x. -/
abbrev Safe (L : Line S) (s : S → ℂ) (x : S) : Prop :=
  L.Low s x 0

private lemma transfer (hg : Coord g x) (hh : Coord h x)
    (ha : L.Frame a x) (hb : L.Frame b x)
    (hs : MeromorphicAt ((s / a) ∘ zoom g x) 0) :
    MeromorphicAt ((s / b) ∘ zoom h x) 0 ∧
      meromorphicOrderAt ((s / a) ∘ zoom g x) 0 =
      meromorphicOrderAt ((s / b) ∘ zoom h x) 0 := by
  let u := delta g x ∘ zoom h x
  have hu0 : u 0 = 0 := by simp [u,hh.zero]
  have hu : AnalyticAt ℂ u 0 := hh.read.mp hg.center.1
  have hud : deriv u 0 ≠ 0 := by
    rw [hh.deriv_eq hg.center.1]
    exact div_ne_zero hg.center.dh_ne hh.dh_ne
  let v := (a / b) ∘ zoom h x
  have hv : AnalyticAt ℂ v 0 := hh.read.mp (ha.1.ratio hb)
  have hvn : v 0 ≠ 0 := by simp [v,hh.zero,ha.2,hb.2]
  have he : (((s / a) ∘ zoom g x) ∘ u) * v =ᶠ[𝓝[≠] 0] (s / b) ∘ zoom h x := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [hh.across.eventually hg.right, hh.across.eventually ha.ev_ne] with z hz hn
    simp only [Pi.mul_apply, Function.comp_apply, u, hz, v, Pi.div_apply]
    field_simp
  rw [← hu0] at hs
  have h := hs.comp_analyticAt hu
  refine ⟨(h.mul hv.meromorphicAt).congr he, ?_⟩
  rw [← meromorphicOrderAt_congr he, meromorphicOrderAt_mul h hv.meromorphicAt]
  simp [meromorphicOrderAt_comp_of_deriv_ne_zero hu hud, hu0,
    hv.meromorphicOrderAt_eq, hv.analyticOrderAt_eq_zero.mpr hvn]

lemma read_mero (hh : Coord h x) (he : L.Frame e x) :
    L.Mero s x ↔ MeromorphicAt ((s / e) ∘ zoom h x) 0 :=
  ⟨fun hs => (transfer (chart x) hh (L.here x) he hs).1,
   fun hs => (transfer hh (chart x) he (L.here x) hs).1⟩

lemma Mero.read (hs : L.Mero s x) (hh : Coord h x) (he : L.Frame e x) :
    MeromorphicAt ((s / e) ∘ zoom h x) 0 :=
  (read_mero hh he).mp hs

lemma Mero.ord (hs : L.Mero s x) (hh : Coord h x) (he : L.Frame e x) :
    L.ord s x = meromorphicOrderAt ((s / e) ∘ zoom h x) 0 :=
  (transfer (chart x) hh (L.here x) he hs).2

lemma Mero.congr (hs : L.Mero s x) (h : s =ᶠ[𝓝[≠] x] t) : L.Mero t x :=
  MeromorphicAt.congr hs ((h.div (EventuallyEq.refl ..)).comp_tendsto (chart x).across')

lemma ord_congr (h : s =ᶠ[𝓝[≠] x] t) : L.ord s x = L.ord t x :=
  meromorphicOrderAt_congr ((h.div (EventuallyEq.refl ..)).comp_tendsto (chart x).across')

lemma Low.congr (hs : L.Low s x k) (h : s =ᶠ[𝓝[≠] x] t) : L.Low t x k :=
  ⟨hs.mero.congr h, by rw [← ord_congr h]; exact hs.le⟩

lemma Step.congr (hs : L.Step s x k) (h : s =ᶠ[𝓝[≠] x] t) : L.Step t x k :=
  ⟨hs.mero.congr h, by rw [← ord_congr h]; exact hs.ord⟩

lemma Step.low (hs : L.Step s x k) : L.Low s x k := ⟨hs.mero, hs.ord.ge⟩

lemma Low.mono (hs : L.Low s x j) (h : i ≤ j) : L.Low s x i :=
  ⟨hs.mero, (WithTop.coe_le_coe.mpr h).trans hs.le⟩

lemma Step.ge (hs : L.Step s x j) (h : L.Low s x i) : i ≤ j :=
  WithTop.coe_le_coe.mp (h.le.trans hs.ord.le)

lemma Step.not_low (hs : L.Step s x i) : ¬ L.Low s x (i+1) :=
  fun h => by have := hs.ge h; omega

lemma Low.step (hs : L.Low s x i) (h : ¬ L.Low s x (i+1)) : L.Step s x i := by
  refine ⟨hs.mero, le_antisymm (le_of_not_gt (fun h' => h ⟨hs.mero, ?_⟩)) hs.le⟩
  cases e : L.ord s x with
  | top => exact le_top
  | coe j =>
    rw [e,WithTop.coe_lt_coe] at h'
    exact WithTop.coe_le_coe.mpr (by omega)

lemma Regular.mero (hs : L.Regular s x) : L.Mero s x :=
  ((read_reg (chart x) (L.here x)).mp hs).meromorphicAt

lemma Regular.safe (hs : L.Regular s x) : L.Safe s x :=
  ⟨hs.mero, ((read_reg (chart x) (L.here x)).mp hs).meromorphicOrderAt_nonneg⟩

lemma Regular.ord_zero (hs : L.Regular s x) : L.ord s x = 0 ↔ s x ≠ 0 := by
  have h := (read_reg (chart x) (L.here x)).mp hs
  rw [hs.mero.ord (chart x) (L.here x), h.meromorphicOrderAt_eq]
  simp [h.analyticOrderAt_eq_zero, (chart x).zero, L.nz]

lemma Frame.step (he : L.Frame e x) : L.Step e x 0 :=
  ⟨he.1.mero, he.1.ord_zero.mpr he.2⟩

lemma Step.frame (hs : L.Step s x 0) (h : L.Regular s x) : L.Frame s x :=
  ⟨h, h.ord_zero.mp hs.ord⟩

lemma Regular.one (hs : L.Regular s x) : L.Low s x 1 ↔ s x = 0 :=
  not_iff_not.mp ⟨fun h => ((hs.safe.step h).frame hs).2, fun h =>
    (Frame.step ⟨hs,h⟩).not_low⟩

lemma ord_top : L.ord s x = ⊤ ↔ s =ᶠ[𝓝[≠] x] 0 := by
  rw [ord, meromorphicOrderAt_eq_top_iff]
  change ((s / L.basis x) =ᶠ[map (zoom (ch x) x) (𝓝[≠] 0)] 0) ↔ _
  rw [(chart x).map_zoom_punct]
  exact eventually_congr (((L.ev_ne x).filter_mono nhdsWithin_le_nhds).mono
    (fun _ hy => by simp [hy]))

lemma low_zero : L.Low 0 x k :=
  ⟨regular_zero.mero, by rw [ord_top.mpr (EventuallyEq.refl ..)]; exact le_top⟩

lemma punct_iff : s =ᶠ[𝓝[≠] x] 0 ↔ ∀ k : ℤ, L.Low s x k := by
  refine ⟨fun h _ => low_zero.congr h.symm, fun h => ?_⟩
  rw [← ord_top (L := L)]
  cases e : L.ord s x with
  | top => rfl
  | coe i =>
    exact False.elim (Step.not_low ⟨(h 0).mero,e⟩ (h _))

lemma Step.ev_ne (hs : L.Step s x k) : ∀ᶠ y in 𝓝[≠] x, s y ≠ 0 := by
  rcases MeromorphicAt.eventually_eq_zero_or_eventually_ne_zero hs.mero with h|h
  · have e : L.ord s x = ⊤ := meromorphicOrderAt_eq_top_iff.mpr h
    exact False.elim (WithTop.coe_ne_top (hs.ord.symm.trans e))
  · rw [← (chart x).map_zoom_punct, eventually_map]
    exact h.mono fun _ hy => (div_ne_zero_iff.mp hy).1

lemma Mero.split (hs : L.Mero s x) : s =ᶠ[𝓝[≠] x] 0 ∨ ∃ k, L.Step s x k := by
  cases e : L.ord s x with
  | top => exact .inl (ord_top.mp e)
  | coe k => exact .inr ⟨_,hs,e⟩

lemma Mero.low (hs : L.Mero s x) : ∃ k, L.Low s x k := by
  rcases hs.split with h|⟨k,h⟩
  · exact ⟨0,low_zero.congr h.symm⟩
  · exact ⟨k,h.low⟩

lemma Mero.punct (hs : L.Mero s x) : ∀ᶠ y in 𝓝[≠] x, L.Regular s y := by
  rw [← (chart x).map_zoom_punct, eventually_map]
  filter_upwards [MeromorphicAt.eventually_analyticAt hs,
    (((zoom _ _).open_source.eventually_mem (chart x).source).and
    ((chart x).across.eventually (L.near x))).filter_mono nhdsWithin_le_nhds] using
    fun _ ha ⟨hz,hy⟩ => ((L.basis_frame hy).read _ hz).mpr ha

lemma Step.ev_frame (hs : L.Step s x k) : ∀ᶠ y in 𝓝[≠] x, L.Frame s y :=
  hs.mero.punct.and hs.ev_ne

lemma Regular.point_eq (hs : L.Regular s x) (ht : L.Regular t x)
    (h : s =ᶠ[𝓝[≠] x] t) : s x = t x := by
  rw [← sub_eq_zero]
  exact (hs.sub ht).one.mp (low_zero.congr
    (h.mono fun _ hy => (sub_eq_zero.mpr hy).symm))

lemma Low.extend (hs : L.Safe s x) : ∃ t, L.Regular t x ∧ s =ᶠ[𝓝[≠] x] t := by
  obtain ⟨v,hv,he⟩ := (MeromorphicAt.meromorphicOrderAt_nonneg_iff hs.mero).mp hs.le
  have hh := chart x
  have hh' : HolAt (v ∘ delta (ch x) x) x :=
    (holAt_iff_analyticAt.mpr (by rw [delta_self]; exact hv)).comp x hh.center.1
  refine ⟨_,(L.here x).1.mul hh', ?_⟩
  rw [← hh.map_zoom_punct, EventuallyEq, eventually_map]
  filter_upwards [he,(hh.left.and (hh.across.eventually (L.ev_ne x))).filter_mono
    nhdsWithin_le_nhds] with z hz h
  simp only [Pi.mul_apply,Function.comp_apply,h.1]
  exact (div_eq_iff h.2).mp hz

/-- Regularize values where possible. -/
def mend (L : Line S) (s : S → ℂ) : S → ℂ := fun x =>
  Classical.epsilon fun z => ∃ t, L.Regular t x ∧ s =ᶠ[𝓝[≠] x] t ∧ z = t x

lemma Regular.mend_eq_of (ht : L.Regular t x) (h : s =ᶠ[𝓝[≠] x] t) :
    L.mend s x = t x := by
  obtain ⟨u,hu,he,he'⟩ : ∃ u, L.Regular u x ∧ s =ᶠ[𝓝[≠] x] u ∧ L.mend s x = u x :=
    Classical.epsilon_spec (show ∃ z, ∃ t, L.Regular t x ∧ s =ᶠ[𝓝[≠] x] t ∧ z = t x
      from ⟨_,_,ht,h,rfl⟩)
  exact he'.trans (hu.point_eq ht (he.symm.trans h))

lemma Regular.mend_eq (hs : L.Regular s x) : L.mend s x = s x :=
  hs.mend_eq_of (EventuallyEq.refl ..)

lemma Regular.eq_of (hs : L.Regular s x) (ht : L.Regular t x)
    (h : s =ᶠ[𝓝[≠] x] t) : s =ᶠ[𝓝 x] t :=
  eventuallyEq_nhds_of_eventuallyEq_nhdsNE h (hs.point_eq ht h)

lemma Mero.mend_eq (hs : L.Mero s x) : L.mend s =ᶠ[𝓝[≠] x] s :=
  hs.punct.mono fun _ => Regular.mend_eq

lemma Low.mend (hs : L.Safe s x) : L.Regular (L.mend s) x :=
  have ⟨_,ht,h⟩ := hs.extend
  ht.congr (eventuallyEq_nhds_of_eventuallyEq_nhdsNE
    (hs.mero.mend_eq.trans h) (ht.mend_eq_of h)).symm

lemma Step.mend (hs : L.Step s x 0) : L.Frame (L.mend s) x :=
  (hs.congr hs.mero.mend_eq.symm).frame hs.low.mend

/-! ## Algebra -/

lemma Mero.add (hs : L.Mero s x) (ht : L.Mero t x) : L.Mero (s + t) x := by
  unfold Mero at *
  rw [div_eq_mul_inv,add_mul]
  exact hs.add ht

lemma Low.add (hs : L.Low s x k) (ht : L.Low t x k) : L.Low (s + t) x k := by
  refine ⟨hs.mero.add ht.mero, (le_min hs.le ht.le).trans ?_⟩
  unfold ord
  rw [div_eq_mul_inv (s + t), add_mul]
  exact meromorphicOrderAt_add hs.mero ht.mero

lemma Mero.neg (hs : L.Mero s x) : L.Mero (-s) x := by
  unfold Mero at *
  rw [div_eq_mul_inv, neg_mul]
  exact hs.neg

lemma ord_neg : L.ord (-s) x = L.ord s x := by
  unfold ord
  rw [div_eq_mul_inv, neg_mul]
  exact meromorphicOrderAt_neg.symm

lemma Low.neg (hs : L.Low s x k) : L.Low (-s) x k :=
  ⟨hs.mero.neg, by rw [ord_neg]; exact hs.le⟩

lemma Mero.sub (hs : L.Mero s x) (ht : L.Mero t x) : L.Mero (s - t) x := by
  rw [sub_eq_add_neg]
  exact hs.add ht.neg

lemma Low.sub (hs : L.Low s x k) (ht : L.Low t x k) : L.Low (s - t) x k := by
  rw [sub_eq_add_neg]
  exact hs.add ht.neg

lemma Step.near (hs : L.Step s x k) (h : L.Low (t - s) x (k+1)) : L.Step t x k :=
  (show L.Low t x k by simpa using (h.mono (by omega : k ≤ k+1)).add hs.low).step
    (fun ht => hs.not_low (by simpa using ht.sub h))

/-- Products in frames. -/
def Mix (L M N : Line S) (x : S) : Prop :=
  ∃ a b, L.Frame a x ∧ M.Frame b x ∧ N.Frame (a * b) x

variable {N : Line S}

lemma Mix.mero (m : Mix L M N x) (hs : L.Mero s x) (ht : M.Mero t x) :
    N.Mero (s * t) x := by
  obtain ⟨_,_,ha,hb,he⟩ := m
  rw [read_mero (chart x) he, ← div_mul_div_comm]
  exact (hs.read (chart x) ha).mul (ht.read (chart x) hb)

lemma Mix.ord (m : Mix L M N x) (hs : L.Mero s x) (ht : M.Mero t x) :
    N.ord (s * t) x = L.ord s x + M.ord t x := by
  have h := m.mero hs ht
  obtain ⟨_,_,ha,hb,he⟩ := m
  rw [h.ord (chart x) he, hs.ord (chart x) ha, ht.ord (chart x) hb, ← div_mul_div_comm]
  exact meromorphicOrderAt_mul (hs.read (chart x) ha) (ht.read (chart x) hb)

lemma Mix.low (m : Mix L M N x) (hs : L.Low s x i) (ht : M.Low t x j) :
    N.Low (s * t) x (i+j) :=
  ⟨m.mero hs.mero ht.mero, by
    rw [m.ord hs.mero ht.mero, WithTop.coe_add]; exact add_le_add hs.le ht.le⟩

lemma Mix.step (m : Mix L M N x) (hs : L.Step s x i) (ht : M.Step t x j) :
    N.Step (s * t) x (i+j) :=
  ⟨m.mero hs.mero ht.mero, by rw [m.ord hs.mero ht.mero, hs.ord, ht.ord, WithTop.coe_add]⟩

omit [IsSurface S] in
lemma Mix.flip (m : Mix L M N x) : Mix M L N x :=
  have ⟨_,_,ha,hb,he⟩ := m
  ⟨_,_,hb,ha,by rw [mul_comm]; exact he⟩

omit [IsSurface S] in
lemma mix_bare : Mix (bare S) L L x :=
  ⟨_,_,bare_frame,L.here x,by rw [one_mul]; exact L.here x⟩

lemma Mero.mul (hf : (bare S).Mero f x) (hs : L.Mero s x) : L.Mero (f * s) x :=
  mix_bare.mero hf hs

lemma Low.mul (hf : (bare S).Low f x i) (hs : L.Low s x j) : L.Low (f * s) x (i+j) :=
  mix_bare.low hf hs

lemma Step.mul (hf : (bare S).Step f x i) (hs : L.Step s x j) : L.Step (f * s) x (i+j) :=
  mix_bare.step hf hs

lemma bare_safe (hf : HolAt f x) : (bare S).Safe f x :=
  (bare_reg.mpr hf).safe

lemma bare_mero (hf : HolAt f x) : (bare S).Mero f x := (bare_safe hf).mero

lemma Mero.smul (hs : L.Mero s x) (c : ℂ) : L.Mero (c • s) x :=
  (bare_mero hol_const).mul hs

lemma Low.smul (hs : L.Low s x k) (c : ℂ) : L.Low (c • s) x k :=
  ((bare_safe hol_const).mul hs).mono (by omega)

lemma Dual.mix (d : L.Dual M) (x : S) : Mix L M (K S) x :=
  have ha := L.here x
  have hb := d _ _ _ ha (chart x)
  ⟨_,_,ha,hb,by
    rw [mul_comm]
    exact ⟨(d.reg_iff ha).mp hb.1,mul_ne_zero hb.2 ha.2⟩⟩

lemma Mix.div_mero (m : Mix L M N x) (ht : N.Mero t x) (hs : L.Mero s x) :
    M.Mero (t / s) x := by
  obtain ⟨_,_,ha,hb,he⟩ := m
  rw [read_mero (chart x) hb]
  refine ((ht.read (chart x) he).div (hs.read (chart x) ha)).congr ?_
  filter_upwards [((chart x).across.eventually ha.ev_ne).filter_mono nhdsWithin_le_nhds]
    with _ hn
  simp only [Function.comp_apply, Pi.div_apply, Pi.mul_apply]
  field_simp

lemma Mix.div_low (m : Mix L M N x) (ht : N.Low t x i) (hs : L.Step s x j) :
    M.Low (t / s) x (i-j) := by
  have h := m.div_mero ht.mero hs.mero
  have h' : N.Low (s * (t / s)) x i := ht.congr (hs.ev_ne.mono fun _ hy => (mul_div_cancel₀ _ hy).symm)
  have hi := h'.le
  rw [m.ord hs.mero h, hs.ord] at hi
  refine ⟨h,?_⟩
  generalize M.ord (t / s) x = k at *
  cases k with
  | top => exact le_top
  | coe k =>
    rw [← WithTop.coe_add, WithTop.coe_le_coe] at hi
    exact WithTop.coe_le_coe.mpr (by omega)

lemma Mix.div_step (m : Mix L M N x) (ht : N.Step t x i) (hs : L.Step s x j) :
    M.Step (t / s) x (i-j) := by
  refine (m.div_low ht.low hs).step (fun hn => ht.not_low ?_)
  exact ((m.low hs.low hn).mono (by omega : i+1 ≤ _)).congr
    (hs.ev_ne.mono fun _ hy => mul_div_cancel₀ _ hy)

lemma Mero.ratio (hs : L.Mero s x) (ht : L.Mero t x) : (bare S).Mero (s / t) x :=
  mix_bare.flip.div_mero hs ht

lemma bare_read (hh : Coord h x) :
    (bare S).Mero f x ↔ MeromorphicAt (f ∘ zoom h x) 0 := by
  rw [read_mero hh bare_frame, div_one]

lemma bare_ord (hf : (bare S).Mero f x) (hh : Coord h x) :
    (bare S).ord f x = meromorphicOrderAt (f ∘ zoom h x) 0 := by
  rw [hf.ord hh bare_frame,div_one]

lemma Mero.zpow (hf : (bare S).Mero f x) (k : ℤ) : (bare S).Mero (f ^ k) x :=
  (bare_read (chart x)).mpr (((bare_read (chart x)).mp hf).zpow _)

lemma Step.zpow (hf : (bare S).Step f x i) (k : ℤ) :
    (bare S).Step (f ^ k) x (k * i) := by
  refine ⟨hf.mero.zpow k, ?_⟩
  rw [bare_ord (hf.mero.zpow k) (chart x)]
  change meromorphicOrderAt ((f ∘ _) ^ k) _ = _
  rw [meromorphicOrderAt_zpow ((bare_read (chart x)).mp hf.mero),
    ← bare_ord hf.mero (chart x), hf.ord, WithTop.coe_mul]

lemma delta_step (hh : Coord h x) : (bare S).Step (delta h x) x 1 := by
  have hm := bare_mero hh.center.1
  refine ⟨hm, ?_⟩
  have he : (delta h x) ∘ zoom h x =ᶠ[𝓝[≠] 0] id :=
    hh.left.filter_mono nhdsWithin_le_nhds
  rw [bare_ord hm hh, meromorphicOrderAt_congr he]
  simp

lemma delta_zpow (hh : Coord h x) (k : ℤ) : (bare S).Step (delta h x ^ k) x k := by
  simpa using (delta_step hh).zpow k

lemma mero_sum {ι : Type*} {d : Finset ι} {u : ι → S → ℂ} (h : ∀ i ∈ d, L.Mero (u i) x) :
    L.Mero (∑ i ∈ d, u i) x :=
  Finset.sum_induction _ (fun s => L.Mero s x) (fun _ _ => Mero.add) regular_zero.mero h

lemma low_sum {ι : Type*} {d : Finset ι} {u : ι → S → ℂ} (h : ∀ i ∈ d, L.Low (u i) x k) :
    L.Low (∑ i ∈ d, u i) x k :=
  Finset.sum_induction _ (fun s => L.Low s x k) (fun _ _ => Low.add) low_zero h

/-! ## Global -/

/-- Not identically zero. -/
def TrueAt (L : Line S) (s : S → ℂ) (x : S) : Prop := ∃ k, L.Step s x k

lemma Step.live (hs : L.Step s x i) : L.TrueAt s x := ⟨_,hs⟩

lemma TrueAt.mero (hs : L.TrueAt s x) : L.Mero s x :=
  have ⟨_,h⟩ := hs
  h.mero

lemma TrueAt.ev_frame (hs : L.TrueAt s x) : ∀ᶠ y in 𝓝[≠] x, L.Frame s y :=
  have ⟨_,h⟩ := hs
  h.ev_frame

lemma TrueAt.ev_ne (hs : L.TrueAt s x) : ∀ᶠ y in 𝓝[≠] x, s y ≠ 0 :=
  have ⟨_,h⟩ := hs
  h.ev_ne

lemma TrueAt.ne (hs : L.TrueAt s x) : ¬ s =ᶠ[𝓝[≠] x] 0 :=
  have ⟨_,h⟩ := hs
  fun hz => WithTop.coe_ne_top (h.ord.symm.trans (ord_top.mpr hz))

lemma locally_true (hs : ∀ y, L.Mero s y) : IsLocallyConstant (L.TrueAt s) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE (g := fun _ => L.TrueAt s x) _ rfl
  rcases (hs x).split with h|⟨_,h⟩
  · exact (eventually_nhdsNE_eventually_nhds_iff.mpr h).mono fun _ hy =>
      propext (iff_of_false (fun ht => ht.ne (hy.filter_mono nhdsWithin_le_nhds))
        (fun ht => ht.ne h))
  · exact h.ev_frame.mono fun _ hy => propext (iff_of_true hy.step.live h.live)

lemma TrueAt.component (hx : L.TrueAt s x) (hs : ∀ y, L.Mero s y)
    {y : S} (hy : y ∈ connectedComponent x) : L.TrueAt s y :=
  (locally_true hs).apply_eq_of_isPreconnected isPreconnected_connectedComponent
    mem_connectedComponent hy ▸ hx

variable [CompactSpace S]

lemma finite_aux {P : S → Prop} (h : ∀ x, ∀ᶠ y in 𝓝[≠] x, P y) :
    {y | ¬ P y}.Finite := by
  change {y | P y} ∈ cofinite
  rw [← codiscrete_eq_cofinite, mem_codiscrete]
  simpa only [disjoint_principal_right,compl_compl] using! h

lemma finite_bad (hs : ∀ y, L.Mero s y) : {x | ¬ L.Regular s x}.Finite :=
  finite_aux fun x => (hs x).punct

lemma finite_div (hs : ∀ y, L.TrueAt s y) : {x | ¬ L.Frame s x}.Finite :=
  finite_aux fun x => (hs x).ev_frame

end Line

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
