module

public import OAI.NumberTheory.Transcendence.Geo.Cycle.Slice
public import OAI.NumberTheory.Transcendence.Geo.Cycle.Count

/-!
# Specialization from analytic counts

Across a face with pure support, a class known to restrict to the
orientation class off the face specializes to m times the face
orientation class, if local transverse slices have m nearby hits
via compatible projection systems.
-/

@[expose] public section
noncomputable section

open Filter Topology Set

namespace OAI.NumberTheory.Transcendence.Betti.Conservation
open Analytic

section

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]

/-- Suitable neighborhood for counting hits in slices. -/
def Counts (q : A → B) (T : Set A) (x : A) (D : Set B) (m : ℕ) (U : Set A) : Prop :=
  ∀ V ∈ 𝓝 x, ∀ᶠ y in 𝓝 (q x), y ∉ D →
    U ∩ T ∩ q ⁻¹' {y} ⊆ V ∧
    (U ∩ T ∩ q ⁻¹' {y}).Finite ∧ (U ∩ T ∩ q ⁻¹' {y}).ncard = m

variable {q : A → B} {T U : Set A} {D : Set B} {m : ℕ}

lemma exists_counts {X : Type} [TopologicalSpace X] {i : X → A}
    (hi : IsEmbedding i) (hr : range i = T) {x : X}
    (h : LocalCount (q ∘ i) x D m) :
    ∃ U ∈ 𝓝 (i x), Counts q T (i x) D m U := by
  subst T
  obtain ⟨O,hO,H⟩ := h
  rw [hi.nhds_eq_comap] at hO
  obtain ⟨U,hU,e⟩ := hO
  refine ⟨U,hU,fun V hV => ?_⟩
  filter_upwards [H _ ((hi.continuous.tendsto x) (inter_mem hU hV))] with y hy hD
  obtain ⟨hle,hf,hc⟩ := hy hD
  have eq : U ∩ range i ∩ q ⁻¹' {y} = i '' (O ∩ (q ∘ i) ⁻¹' {y}) := by
    ext a
    constructor
    · rintro ⟨⟨hu,⟨z,rfl⟩⟩,hq⟩
      exact ⟨z,⟨e hu,hq⟩,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨(hle hz).1,⟨_,rfl⟩⟩,hz.2⟩
  rw [eq,hi.injective.injOn.ncard_image]
  exact ⟨image_subset_iff.mpr (fun _ hz => (hle hz).2), hf.image _, hc⟩

variable [Plots A] [Plots B] {a : ℕ} {r : ℝ}

def Wide (e : Chart A (Cn a × B)) (r : ℝ) (y : B) :=
  ∀ w : Disk a r, (w.val,y) ∈ e.target

namespace Wide

variable {e : Chart A (Cn a × B)} {y : B}

def map (h : Wide e r y) : C(Disk a r, A) where
  toFun w := e.symm (w.val, y)
  continuous_toFun := e.symm.continuousOn.comp_continuous (by fun_prop) h

lemma mem (h : Wide e r y) (w) : h.map w ∈ e.source :=
  e.map_target (h w)

lemma apply_map (h : Wide e r y) (w) :
    e (h.map w) = (w.val,y) := e.right_inv (h w)

end Wide

lemma wide_small {e : Chart A (Cn a × B)} {y : B} (hy : (0, y) ∈ e.target) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ y' in 𝓝 y, Wide e r y' := by
  obtain ⟨V,hV,O,hO,h⟩ := mem_nhds_prod_iff.mp (e.open_target.mem_nhds hy)
  obtain ⟨s,hs,hsV⟩ := Metric.mem_nhds_iff.mp hV
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs)] with r hr
  filter_upwards [hO] with y' hy'
  exact fun w => h ⟨hsV (Metric.ball_subset_ball hr.le w.2),hy'⟩

lemma Counts.slice {x : A} (hc : Counts q T x D m U)
    (e : Chart A (Cn a × B)) (hx : x ∈ e.source) (hs : e.source ⊆ U)
    (hx0 : (e x).1 = 0) (he : ∀ x', (e x').2 = q x') (hr : 0 < r) :
    ∀ᶠ y in 𝓝 (q x), y ∉ D → ∀ h : Wide e r y,
      (h.map ⁻¹' T).Finite ∧ (h.map ⁻¹' T).ncard = m ∧
      ∀ w, h.map w ∈ T → ‖w.val‖ < r/2 := by
  have hv : ∀ᶠ z in 𝓝 x, z ∈ e.source ∧ ‖(e z).1‖ < r/2 :=
    (e.open_source.eventually_mem hx).and
      ((e.continuousAt hx).fst.norm.eventually (gt_mem_nhds (by simpa [hx0] using half_pos hr)))
  filter_upwards [hc _ hv] with y hy hyD h
  obtain ⟨hle,hf,hn⟩ := hy hyD
  have b : BijOn h.map (h.map ⁻¹' T) (U ∩ T ∩ q ⁻¹' {y}) := by
    refine ⟨fun w hw => ⟨⟨hs (h.mem w),hw⟩, ?_⟩, fun w _ w' _ eq => Subtype.ext ?_, ?_⟩
    · rw [mem_preimage,mem_singleton_iff,← he,h.apply_map]
    · have := congrArg e eq
      rw [h.apply_map,h.apply_map] at this
      exact congrArg Prod.fst this
    · intro z hz
      let w : Disk a r :=
        ⟨(e z).1, mem_ball_zero_iff.mpr ((hle hz).2.trans (half_lt_self hr))⟩
      have eq : h.map w = z := by
        apply e.injOn (h.mem _) (hle hz).1
        refine (h.apply_map _).trans ?_
        exact Prod.ext rfl ((he z).trans hz.2).symm
      exact ⟨w, show h.map w ∈ T from eq.symm ▸ hz.1.2, eq⟩
  refine ⟨(hf.subset (image_subset_iff.mpr b.mapsTo)).of_finite_image b.injOn,b.ncard_eq.trans hn, fun w hw => ?_⟩
  simpa only [h.apply_map] using (hle (b.mapsTo hw)).2

variable {G : Type} [TopologicalSpace G] [Plots G]
    {R : Type} [CommRing R] {c : subH R Tᶜ (2*a)} {i : C(G,A)}

def Arc (y : B) (D : Set B) :=
  ∃ g : C(ℂ,B), g 0 = y ∧ ∀ z, g z ∈ D → z = 0

lemma Good.center [ThetaPurity] (good : Good a q T c i)
    {x : A} (hc : Counts q T x D m U) (arc : Arc (q x) D)
    (e : Chart A (Cn a × B)) (hx : x ∈ e.source) (hs : e.source ⊆ U)
    (hx0 : (e x).1 = 0) (he : ∀ x', (e x').2 = q x')
    (hi : ∀ x' ∈ e.source, q x' ∉ D → x' ∈ range i)
    (hr : 0 < r) (wide : ∀ᶠ y in 𝓝 (q x), Wide e r y)
    (g : C(Disk a r,A)) (eg : ∀ w, g w ∈ e.source ∧ e (g w) = (w.val,q x))
    (w₀ : Disk a r) (hw : w₀.val = 0) (hg : MapsTo g {w₀}ᶜ Tᶜ) :
    subPull R g hg _ c = m • theta R a {w₀} := by
  obtain ⟨γ,eγ,hγ⟩ := arc
  have tγ : Tendsto γ (𝓝 0) (𝓝 (q x)) := eγ ▸ γ.continuous.continuousAt
  obtain ⟨s,hpos,H⟩ := Metric.eventually_nhds_iff.mp
    (tγ.eventually (wide.and (hc.slice e hx hs hx0 he hr)))
  let P := Metric.ball (0:ℂ) s
  let p₀ : P := ⟨0,Metric.mem_ball_self hpos⟩
  have : ContractibleSpace P := (convex_ball _ _).contractibleSpace ⟨_,p₀.property⟩
  obtain ⟨p,hp⟩ : ∃ p : P, γ p ∉ D := by
    have hh : ∀ᶠ p in 𝓝[≠] (0:ℂ), p ∈ P ∧ p ≠ 0 :=
      (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hpos))).and
        self_mem_nhdsWithin
    obtain ⟨p,hp,hp'⟩ := hh.exists
    exact ⟨⟨p,hp⟩,fun h => hp' (hγ _ h)⟩
  have hv (t : P) : Wide e r (γ t) := (H t.property).1
  let F : C(Disk a r × P, A) :=
    ⟨fun z => e.symm (z.1.val,γ z.2), e.symm.continuousOn.comp_continuous
      (by fun_prop) (fun z => hv z.2 z.1)⟩
  have eF w : g w = F (w,p₀) := by
    change _ = e.symm (w.val,γ 0)
    rw [eγ, ← (eg w).2]; exact (e.left_inv (eg w).1).symm
  obtain ⟨hf,hn,-⟩ := (H p.property).2 hp (hv p)
  rw [← hn]
  refine disk_conservation c F ?_ g _ p₀ p eF (fun _ => rfl) w₀ hw hg hf ?_
  · intro w t hw'
    by_cases ht : γ t ∈ D
    · rw [show t = p₀ from Subtype.ext (hγ _ ht), ← eF] at hw'
      have h : w = w₀ := by
        by_contra h; exact hg (show w ∈ {w₀}ᶜ from h) hw'
      rw [h]
      exact center_small w₀ hw
    · exact ((H t.property).2 ht (hv t)).2.2 w hw'
  · have eq w : q ((hv p).map w) = γ p := by rw [← he, (hv p).apply_map]
    refine good.pull _ (fun u => (e u).1) (fun w => ?_)
      (fun w => congrArg Prod.fst ((hv p).apply_map w)) _ eq hf
      (fun w => hi _ ((hv p).mem w) (by rw [eq]; exact hp))
    exact (e.holIsoAt ((hv p).mem w)).congr
      (.of_forall fun _ => Prod.ext rfl (he _))

lemma Projects.disk (hp : Projects T q) {x : A} (hx : x ∈ T) (hU : U ∈ 𝓝 x)
    {z : A → Cn a} (hz : HolIsoAt (fun t => (z t,q t)) x) (hz0 : z x = 0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ (w₀ : Disk a r) (d : C(Disk a r,A)),
      w₀.val = 0 ∧ d w₀ = x ∧ Transverse a {w₀} T d ∧
      ∀ w, d w ∈ U ∧ z (d w) = w.val ∧ q (d w) = q x := by
  obtain ⟨e,he,eq,hs⟩ := hz.exists_chart_subset (inter_mem hU (hp.isolated hx))
  have ex : e x = (0, q x) := by simp [eq,hz0]
  filter_upwards [wide_small (ex ▸ e.map_source he), self_mem_nhdsWithin] with r hw hr
  have h := hw.self_of_nhds
  let w₀ : Disk a r := ⟨0,Metric.mem_ball_self hr⟩
  have em : h.map w₀ = x :=
    e.injOn (h.mem _) he ((h.apply_map _).trans ex.symm)
  have ec w := (congrFun eq.symm (h.map w)).trans (h.apply_map w)
  have ez w := congrArg Prod.fst (ec w)
  have ep w := congrArg Prod.snd (ec w)
  refine ⟨w₀,h.map,rfl,em,?_,fun w => ⟨(hs (h.mem _)).1,ez w,ep w⟩⟩
  have et : {w₀} = h.map ⁻¹' T := by
    ext w
    rw [mem_singleton_iff, mem_preimage]
    exact ⟨by rintro rfl; rwa [em], fun ht =>
      Subtype.ext ((ez w).symm.trans ((congrArg z ((hs (h.mem w)).2 ht (ep w))).trans hz0))⟩
  rw [et]
  exact hp.transverse _ z (fun w => eq ▸ e.holIsoAt (h.mem w)) ez _ ep

variable {F L : Type} [TopologicalSpace F] [Plots F] [TopologicalSpace L] [Plots L]

/-- Specialization formula from the analytic local count and projection systems. -/
lemma Good.specialize [Purity] (good : Good a q T c i)
    (f : C(F,A)) (p : F → L) (j : L → B) (sq : ∀ x, q (f x) = j (p x))
    (hs : PureSupport a (f ⁻¹' T)) (hp : Projects (f ⁻¹' T) p)
    (coords : ∀ x ∈ f ⁻¹' T, ∃ z : A → Cn a, z (f x) = 0 ∧
      HolIsoAt (fun t => (z t,q t)) (f x) ∧ HolIsoAt (fun t => (z (f t),p t)) x)
    (count : ∀ x ∈ f ⁻¹' T, ∃ U ∈ 𝓝 (f x), Counts q T (f x) D m U)
    (arc : ∀ y, Arc (j y) D)
    (cover : ∀ x ∈ f ⁻¹' T, ∀ᶠ t in 𝓝 (f x), q t ∉ D → t ∈ range i) :
    subPull R f (s := (f ⁻¹' T)ᶜ) (mapsTo_preimage _ Tᶜ) _ c = m • theta R a (f ⁻¹' T) := by
  apply eq_of_transverse hs
  intro x hx
  obtain ⟨z,hz0,hz,hf⟩ := coords x hx
  obtain ⟨U,hU,hc⟩ := count x hx
  obtain ⟨e,he,ee,sub⟩ := hz.exists_chart_subset (inter_mem hU (cover x hx))
  have ex : e (f x) = (0, q (f x)) := by simp [ee,hz0]
  have disks := hp.disk hx ((f.continuous.tendsto x) (e.open_source.mem_nhds he))
    (z := z ∘ f) hf hz0
  obtain ⟨r,⟨w,d,w0,dw,ht,ed⟩,wide,hr⟩ :=
    (disks.and ((wide_small (ex ▸ e.map_source he)).and
      (eventually_mem_set.mpr self_mem_nhdsWithin))).exists
  refine ⟨r,w,d,dw,ht,?_⟩
  rw [subPull_comp_apply, map_nsmul, (point_pure w).subPull_theta R hs ht]
  refine good.center hc (by rw [sq]; exact arc _) e he (subset_trans sub inter_subset_left)
    (congrArg Prod.fst ex) (fun t => by rw [ee]) (fun t ht => (sub ht).2)
    hr wide _ (fun v => ⟨(ed v).1,?_⟩) _ w0 _
  rw [ContinuousMap.comp_apply]
  simp only [ee,sq,(ed v).2.2]
  exact Prod.ext (ed v).2.1 rfl

end

end OAI.NumberTheory.Transcendence.Betti.Conservation
