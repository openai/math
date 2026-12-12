module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.MonodromyGeometry
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.KernelCovers
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SurfaceCosts
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.SurfaceCalculus
import OAI.NumberTheory.Transcendence.Arith.Local.Ax

/-!
# Cost of fields by trivialization

For *Arithmetic estimates* §C and *p-adic Schanuel* §9. Assembles `Cargo`: field cost by covering
convention; get and compare fields on all compactified trivializers
even starting from Hölder in local branched charts.

## Proof sketch

* For a vessel we want a field upstairs on its compactification
  in accordance with any given field admitting Hölder overlooks
  over downstairs cap points. Make such a definition around a
  **single** point of the upstairs cap, using a common
  parametrization (`cross`) and aligning the two frames
  (change ratio locally constant; parameter domain can be taken
  connected), thus finding a value at the point with Hölder
  control in accordance with the required values on the whole
  nearby punctured neighborhood (`reach`). Here we use that Hölder
  descends through our extra parameter: this is local descent via
  a monomial (`descend`).

* Thus fields transport across vessels; holds also for the kernel
  vessel corresponding to the kernel roof. And the vessel factors
  through the kernel vessel up to a locally constant gauge (`EquivariantGeometry`).
  So for the cost we can compare using degree scaling (`FieldRecovery.Course`)
  and invariance (`FieldRecovery.Arch`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter Function
open scoped Topology

universe u

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
  {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U]
  {p : U → S}
  {X : Type u} [MetricSpace X]
  {ρ : deck p →* (X ≃ᵢ X)}

namespace TrivializationEstimates

open scoped NNReal ENNReal

/-! ## Hölder descent at branch points -/

open Polynomial in
lemma near_root {n : ℕ} (hn : n ≠ 0) (x y : ℂ) :
    ∃ z, z ^ n = y ∧ dist x z ≤ dist (x ^ n) y ^ (n : ℝ)⁻¹ := by
  simp only [dist_eq_norm]
  obtain ⟨z, hz, h⟩ := Arith.Local.exists_root_norm_sub_le
    (f := Polynomial.X ^ n - Polynomial.C y) (x := x)
    (ε := ‖x ^ n - y‖ ^ (n : ℝ)⁻¹) (IsAlgClosed.splits _)
    (by rwa [natDegree_X_pow_sub_C, Nat.pos_iff_ne_zero]) (by positivity)
    (by rw [(monic_X_pow_sub_C y hn).leadingCoeff, norm_one, one_mul,
        natDegree_X_pow_sub_C, Real.rpow_inv_natCast_pow (norm_nonneg _) hn]
        simp)
  exact ⟨z, by simpa [Polynomial.IsRoot, sub_eq_zero] using hz, h⟩

abbrev Bound (F : ℂ → X) :=
  ∃ C t : ℝ≥0, 0 < t ∧ ∃ D ∈ 𝓝 0, HolderOnWith C t F D

lemma descend {n : ℕ} (hn : 0 < n) {F : ℂ → X} (h : Bound (fun z => F (z ^ n))) :
    Bound F := by
  obtain ⟨C, t, ht, D, hd, H⟩ := h
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp hd
  refine ⟨C, (n : ℝ≥0)⁻¹ * t, by positivity, _, ball_mem_nhds _ (pow_pos hr n), ?_⟩
  intro x hx y hy
  obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq x hn
  obtain ⟨w, rfl, e⟩ := near_root hn.ne' z y
  simp only [mem_ball, dist_zero_right, norm_pow,
    pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le hn.ne'] at hx hy
  rw [NNReal.coe_mul, ENNReal.rpow_mul]
  apply H.edist_le_of_le (h (mem_ball_zero_iff.mpr hx)) (h (mem_ball_zero_iff.mpr hy))
  rw [edist_dist, edist_dist, NNReal.coe_inv, NNReal.coe_natCast,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity)]
  exact ENNReal.ofReal_le_ofReal e

section Align

variable [WSpace X]

omit [ChartedSpace ℂ U] in
/-- Align frames over common points; locally constant ratio.
For the second frame, assumptions as MetricVelocity.Lens DeckLens. -/
lemma align {A Y : Type} [TopologicalSpace A] [TopologicalSpace Y]
    (hp : Reg p) (v : GeometricSystem ρ)
    (R : Y → S → Prop) (frame : Y → U → X ≃ᵢ X)
    (loc : ∀ y x, R y (p x) → ∀ᶠ z in 𝓝 (y,x),
      R z.1 (p z.2) → frame z.1 z.2 = frame y x)
    (change : ∀ (γ : deck p) y x, R y (p x) → frame y (γ.val x) * ρ γ = frame y x)
    {k : A → v.T} {j : A → Y}
    (ck : Continuous k) (cj : Continuous j) (eq : ∀ a, R (j a) (v.b (k a))) :
    ∃ g : A → (X ≃ᵢ X), IsLocallyConstant g ∧ ∀ a x, v.b (k a) = p x →
      g a = v.frame (k a) x / frame (j a) x := by
  choose y e using fun a => hp.surj (v.b (k a))
  let ratio a := v.frame (k a) (y a) / frame (j a) (y a)
  have rel a x (h : v.b (k a) = p x) : R (j a) (p x) := h ▸ eq a
  have ra a x (h : v.b (k a) = p x) : ratio a = v.frame (k a) x / frame (j a) x := by
    obtain ⟨γ, hy⟩ := hp.transitive ((e a).trans h).symm
    unfold ratio
    rw [← v.compat γ _ x h, ← change γ _ x (rel a x h), hy, mul_div_mul_right_eq_div]
  have lc : IsLocallyConstant ratio := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro a
    obtain ⟨w, cw, ew⟩ := EquivariantGeometry.germ_lift hp.cover.isLocalHomeomorph (t := y a)
      (by rw [e]; exact (v.finite.hol.continuous.comp ck).tendsto a)
    filter_upwards [ew,
      ((ck.tendsto a).prodMk_nhds cw).eventually (v.const _ _ (e a).symm),
      ((cj.tendsto a).prodMk_nhds cw).eventually
        (loc _ _ (rel _ _ (e a).symm))] with b h h₁ h₂
    rw [ra b (w b) h.symm]
    exact congrArg₂ (· / ·) (h₁ h.symm) (h₂ (rel _ _ h.symm))
  exact ⟨ratio, lc, ra⟩

end Align

lemma tendstoPow (p : ℕ) (hp : 0 < p) : Tendsto (fun z : ℂ => z ^ p) (𝓝 0) (𝓝 0) := by
  simpa [zero_pow hp.ne'] using (continuous_id.tendsto (0 : ℂ)).pow p

/-- Put two branched charts over a common parameter, the first
via a power in a suitable coordinate. -/
lemma cross [IsSurface S] [IsSurface T] {y : T} {b : T → S} {d : ℂ → S}
    (hb : FiniteHol b) (hd : HolAt d 0) (he : d 0 = b y)
    (nc : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), d z = b y) :
    ∃ (e : Tile T) (n : ℕ) (j : ℂ → ℂ), 0 < n ∧ 0 ∈ e.source ∧ e 0 = y ∧
      AnalyticAt ℂ j 0 ∧ j 0 = 0 ∧
      ∀ᶠ z in 𝓝 0, d (j z) = b (e (z ^ n)) := by
  obtain ⟨c, hc, hc'⟩ := Tile.exists_center (b y)
  obtain ⟨m, e, hm, he₀, rfl, eq⟩ :=
    FiniteSurfaceMaps.power (hb.hol y) (FiniteSurfaceMaps.moving (hb.finite _)) c hc hc'.symm
  obtain ⟨n, k, hn, hk, hk₀, dk⟩ :=
    FiniteSurfaceMaps.power hd (by rwa [he]) c hc (he.trans hc'.symm)
  refine ⟨e, n, fun z => k (z ^ m), hn, he₀, rfl, ?_, by simp [zero_pow hm.ne', hk₀], ?_⟩
  · exact (holAt_iff_analyticAt.mp
      (k.hol (by rw [zero_pow hm.ne']; exact hk))).comp (analyticAt_id.pow _)
  filter_upwards [(tendstoPow m hm).eventually (k.open_source.eventually_mem hk),
    (tendstoPow n hn).eventually (e.open_source.eventually_mem he₀)] with z h g
  rw [(dk _ h).2, (eq _ g).2, pow_right_comm]

/-- Patch for branched overlap: parameter disk with at most
its center deleted, connected, alignment over the interior. -/
lemma patch {c : Cap S} {t : Cap T} {q : T → S} {b : t.X → c.X}
    (hz : Prolong t c q b)
    (e : Tile t.X) {n : ℕ} {d : ℂ → c.X} {V : Set ℂ} {j : ℂ → ℂ}
    (he : 0 ∈ e.source) (hn : 0 < n)
    (hj : AnalyticAt ℂ j 0) (nh : V ∈ 𝓝 (j 0))
    (cross : ∀ᶠ z in 𝓝 0, d (j z) = b (e (z ^ n))) :
    ∃ D ∈ 𝓝 0, MapsTo j D V ∧ (∃ M, LipschitzOnWith M j D) ∧
      ∃ B : Set ℂ, ConnectedSpace B ∧ B ⊆ D ∧
        (∀ z ∈ D, (z = 0 → e 0 ∈ range t.ι) → z ∈ B) ∧
        Continuous (fun z : B => j z) ∧
        ∃ k : B → T, Continuous k ∧
          (∀ z, t.ι (k z) = e ((z : ℂ) ^ n)) ∧
          (∀ z : B, d (j z.val) = c.ι (q (k z))) := by
  let w (z : ℂ) := e (z ^ n)
  have te := tendstoPow n hn
  -- Shrink so D ∩ A (origin included iff in the interior surface)
  -- maps to the interior, and is connected.
  let A := {z : ℂ | z = 0 → e 0 ∈ range t.ι}
  have ac : Aᶜ.Countable := (countable_singleton 0).mono fun _ h =>
    by_contra fun ne => h (fun h' => (ne h').elim)
  have rg : ∀ᶠ y in 𝓝 (e 0), y ≠ e 0 → y ∈ range t.ι :=
    eventually_nhdsWithin_iff.mp (nhdsNE_le_cofinite (e 0) t.finite)
  obtain ⟨M, u, hu, lip⟩ := hj.contDiffAt.exists_lipschitzOnWith
  have near : ∀ᶠ z in 𝓝 0, z ∈ u ∧ ContinuousAt w z ∧ j z ∈ V ∧
      d (j z) = b (w z) ∧ (z ∈ A → w z ∈ range t.ι) := by
    filter_upwards [hu, te.eventually (e.open_source.eventually_mem he),
      ((e.continuousAt he).tendsto.comp te).eventually rg,
      hj.continuousAt nh, cross] with z uz ez rz vz cz
    refine ⟨uz, (e.continuousAt ez).comp (f := fun z => z ^ n) (continuousAt_id.pow _), vz, cz, fun hz => ?_⟩
    by_cases eq : w z = e 0
    · exact eq.symm ▸ hz (eq_zero_of_pow_eq_zero (e.injOn ez he eq))
    exact rz eq
  obtain ⟨D, hD, h, -, pc⟩ := FiniteSurfaceMaps.disk near ac
  let B := D ∩ A
  have : ConnectedSpace B := isConnected_iff_connectedSpace.mp pc.isConnected
  have lipD : LipschitzOnWith M j D := lip.mono fun _ hz => (h hz).1
  have hV : MapsTo j D V := fun _ hz => (h hz).2.2.1
  choose k eq using fun z : B => (h z.prop.1).2.2.2.2 z.prop.2
  have ck : Continuous k := by
    rw [t.embed.isInducing.continuous_iff]
    exact (continuousOn_iff_continuous_domRestrict.mp
      (show ContinuousOn w B from fun _ hz => (h hz.1).2.1.continuousWithinAt)).congr
        (fun z => (eq z).symm)
  have cj := continuousOn_iff_continuous_domRestrict.mp
    (show ContinuousOn j B from lipD.continuousOn.mono inter_subset_left)
  refine ⟨D, hD, hV, ⟨_, lipD⟩, B, inferInstance, inter_subset_left,
    fun _ m a => ⟨m,a⟩, cj, k, ck, eq, fun z => ?_⟩
  rw [← hz.comm, eq z]
  exact (h z.prop.1).2.2.2.1

variable [WSpace X] {f : U → X} {c : Cap S}

omit [ChartedSpace ℂ U] in
lemma reach (hp : Reg p) (v : GeometricSystem ρ) {b} (hz : Prolong v.cap c v.b b)
    {y} (L : LocalTrivialization ρ f c (b y)) :
    ∃ a : X,
      (∀ t, v.cap.ι t = y → ∀ x, v.b t = p x → a = v.frame t x (f x)) ∧
      ∀ F : v.cap.X → X,
        (∀ t x, v.b t = p x → F (v.cap.ι t) = v.frame t x (f x)) →
        F y = a → ∃ e : Tile v.cap.X, 0 ∈ e.source ∧ e 0 = y ∧ Bound (F ∘ e) := by
  obtain ⟨e, n, j, hn, he, rfl, hj, jo, cross⟩ :=
    cross (hz.finiteHol v.finite) L.hol L.zero L.nc
  let w (z : ℂ) := e (z ^ n)
  have w0 : w 0 = e 0 := congrArg _ (zero_pow hn.ne')
  obtain ⟨D,hD,V,⟨M,lipD⟩,B,conn,sub,mem,cj,k,ck,eq,matchBase⟩ :=
    patch hz e he hn hj (show L.V ∈ 𝓝 (j 0) by rw [jo]; exact L.nhds) cross
  obtain ⟨r,lc,ra⟩ := align hp v (fun z s => z ∈ L.V ∧ L.d z = c.ι s) L.frame
    (fun z x h => (L.const z h.1 x h.2).mono fun _ e h' => e h'.2)
    (fun γ z x h => L.compat γ z h.1 x h.2)
    ck cj (fun z => ⟨V (sub z.prop), matchBase z⟩)
  obtain ⟨a⟩ := (inferInstance : Nonempty B)
  let g := r a
  have value (z : B) (x) (h : v.b (k z) = p x) :
      g (L.field (j z)) = v.frame (k z) x (f x) := by
    rw [L.value _ (V (sub z.prop)) x (h ▸ matchBase z)]
    change (r a * L.frame _ x) (f x) = _
    rw [lc.apply_eq_of_preconnectedSpace a z, eq_div_iff_mul_eq'.mp (ra z x h)]
  refine ⟨g (L.field (j 0)), ?_, fun F hF F0 => ⟨e, he, rfl, descend hn ?_⟩⟩
  · intro t ht
    let o : B := ⟨0, mem _ (mem_of_mem_nhds hD) (fun _ => ⟨_, ht⟩)⟩
    rw [show t = k o from v.cap.embed.injective
      ((ht.trans w0.symm).trans (eq o).symm)]
    exact value o
  · have rep z (hz : z ∈ D) : F (w z) = g (L.field (j z)) := by
      by_cases h : z = 0
      · rwa [h, w0]
      let a : B := ⟨z, mem z hz (fun e => (h e).elim)⟩
      obtain ⟨x, hx⟩ := hp.surj (v.b (k a))
      rw [show w z = _ from (eq a).symm, hF _ _ hx.symm]
      exact (value a x hx.symm).symm
    obtain ⟨C, t, ht, H⟩ := L.hold
    have I := H.comp lipD.holderOnWith V
    refine ⟨C * M ^ (t : ℝ), t * 1, mul_pos ht one_pos, D, hD, ?_⟩
    intro z hz z' hz'
    change edist (F (w _)) (F (w _)) ≤ _
    rw [rep _ hz, rep _ hz', g.edist_eq]
    exact I.edist_le hz hz'

omit [ChartedSpace ℂ U] in
lemma from_overlook (hp : Reg p) (L : ∀ s, Nonempty (LocalTrivialization ρ f c s))
    (v : GeometricSystem ρ) : ∃ F, v.Carries f F := by
  obtain ⟨b, hb, -⟩ := CoverCompactification.prolong v.finite.hol v.finite.proper v.cap c
  choose F eq tiles using fun y => reach hp v hb (y := y) (L _).some
  have value t x := eq _ t rfl x
  refine ⟨F, value, ?_⟩
  intro d z hz
  obtain ⟨e, he, ed, C, t, ht, u, hu, H⟩ := tiles (d z) F value rfl
  obtain ⟨A, h⟩ := hold_of_tile e (d.hol hz) (ed ▸ e.map_source he)
    (by rwa [← ed, e.left_inv he]) H
  exact ⟨A, t, ht, h⟩

omit [ChartedSpace ℂ U] [WSpace X] in
lemma overlook [IsSurface T] {b : T → c.X} {F : T → X} (bh : Hol b)
    (op : IsOpenMap b) (hf : Hold F)
    (frame : T → U → X ≃ᵢ X)
    (law : ∀ t x, b t = c.ι (p x) →
      (∀ᶠ z in 𝓝 (t,x), b z.1 = c.ι (p z.2) → frame z.1 z.2 = frame t x) ∧
      (∀ γ : deck p, frame t (γ.val x) * ρ γ = frame t x) ∧
      F t = frame t x (f x)) (y) :
    Nonempty (LocalTrivialization ρ f c (b y)) := by
  obtain ⟨e, he, rfl⟩ := Tile.exists_center y
  obtain ⟨A, r, hr, D, hD, H⟩ := hf e 0 he
  refine ⟨⟨b ∘ e, (bh _).comp _ (e.hol he), rfl, ?_, D ∩ e.source,
    inter_mem hD (e.open_source.mem_nhds he), frame ∘ e, ?_,
    fun γ _ _ _ h => (law _ _ h).2.1 γ, F ∘ e, fun _ _ _ h => (law _ _ h).2.2,
    A, r, hr, H.mono inter_subset_left⟩⟩
  · intro h
    apply FiniteSurfaceMaps.moving (p := id) (x := b (e 0)) (finite_singleton _)
    unfold FiniteSurfaceMaps.Still
    refine Eventually.filter_mono (op.nhds_le _) ?_
    rw [← e.map_nhds_eq he]
    exact h
  · intro z hz x eq
    have t : Tendsto (fun a : ℂ × U => (e a.1, a.2)) (𝓝 (z,x)) (𝓝 (e z, x)) :=
      ((e.continuousAt hz.2).tendsto.comp (continuous_fst.tendsto (z,x))).prodMk_nhds continuousAt_snd
    exact t.eventually (law _ _ eq).1

variable [IsSurface S]

omit [WSpace X] [IsSurface S] in
lemma inside [IsSurface U]
    (hp : Reg p) (bh : Hol p) (e : Equivariant ρ f) (hf : Hold f)
    (c : Cap S) (s : S) : Nonempty (LocalTrivialization ρ f c (c.ι s)) := by
  obtain ⟨d⟩ := EquivariantGeometry.taut hp ρ
  obtain ⟨y,rfl⟩ := hp.surj s
  refine overlook (c.hol.comp bh) (c.embed.isOpenMap.comp hp.cover.isOpenMap)
    hf d.g ?_ y
  intro t x eq
  have h := c.embed.injective eq
  refine ⟨(d.const t x h).mono fun _ g k => g (c.embed.injective k),
    fun γ => d.compat γ _ _ h, ?_⟩
  obtain ⟨γ, rfl⟩ := d.full t x h
  rw [d.value]
  exact e γ x

lemma compact [CompactSpace S] [IsSurface U]
    (hp : Reg p) (bh : Hol p) (e : Equivariant ρ f) (hf : Hold f) (v : GeometricSystem ρ) :
    ∃ F, v.Carries f F :=
  from_overlook hp (c := Cap.refl S) (inside hp bh e hf _) v

omit [ChartedSpace ℂ U] [IsSurface S] in
lemma overlooks [ConnectedSpace S] (c : Cap S)
    {v : GeometricSystem ρ} {F} (h : v.Carries f F) :
    ∀ s, Nonempty (LocalTrivialization ρ f c s) := by
  obtain ⟨b, hz, -⟩ := CoverCompactification.prolong v.finite.hol v.finite.proper v.cap c
  have hb := hz.finiteHol v.finite
  have := c.conn
  have : Nonempty v.cap.X := Nonempty.map v.cap.ι inferInstance
  let d := v.cap.embed.toOpenPartialHomeomorph _
  intro s
  obtain ⟨y,rfl⟩ := hb.surj s
  refine overlook hb.hol hb.isOpenMap h.hold (v.frame ∘ d.symm) ?_ y
  intro y x eq
  obtain ⟨t, ht, rfl⟩ := (hz.fiber (p x)).subset eq
  have li t : d.symm (v.cap.ι t) = t := d.left_inv trivial
  simp only [comp_apply, li]
  refine ⟨?_, fun γ => v.compat γ t x ht, h.eq t x ht⟩
  have T : Tendsto (fun z : v.cap.X × U => (d.symm z.1, z.2)) (𝓝 (v.cap.ι t, x)) (𝓝 (t,x)) :=
    ((d.tendsto_symm (x := t) trivial).comp
      (continuous_fst.tendsto (v.cap.ι t,x))).prodMk_nhds continuousAt_snd
  filter_upwards [T.eventually (v.const t x ht)] with z hzc e
  apply hzc
  obtain ⟨s, hs, eq⟩ := (hz.fiber (p z.2)).subset e
  rw [← eq, li]
  exact hs

omit [ChartedSpace ℂ U] [IsSurface S] in
lemma transfer [ConnectedSpace S] (c : Cap S) (hp : Reg p)
    {v : GeometricSystem ρ} {F} (h : v.Carries f F) (w : GeometricSystem ρ) :
    ∃ G, w.Carries f G :=
  from_overlook hp (overlooks c h) w

open EquivariantGeometry

lemma kernel [Hoist] [IsSurface U]
    (hp : Reg p) (bh : Hol p) (c : Nonempty (Cap S))
    (hw : ∀ γ, WMap (ρ γ)) (hr : (range (ρ : deck p → X ≃ᵢ X)).Finite) :
    ∃ r : Roof p, Nonempty (Berth ρ r) ∧ ρ.ker ≤ r.ψ.ker := by
  have : Finite ρ.range := hr.to_subtype
  obtain ⟨r, eq⟩ := Hoist.kernel_roof hp bh c ρ.ker inferInstance inferInstance
  exact ⟨r, Berth.exists hp r eq.le hw, eq.ge⟩

omit [WSpace X] in
lemma continuous_twist {A : Type} [TopologicalSpace A] {r : A → (X ≃ᵢ X)}
    (lc : IsLocallyConstant r) {h : A → X} (ch : Continuous h) :
    Continuous fun x => r x (h x) := by
  let : TopologicalSpace (X ≃ᵢ X) := ⊥
  have : DiscreteTopology (X ≃ᵢ X) := ⟨rfl⟩
  have e : Continuous (fun p : (X ≃ᵢ X) × X => p.1 p.2) :=
    continuous_prod_of_discrete_left.mpr (fun i => i.continuous)
  exact e.comp (lc.continuous.prodMk ch)

section

variable [Space X] [CompleteSpace X] [DiskSpace X] [PureSpace X]
  [FieldRecovery.Course.{u}] [FieldRecovery.Arch.{u,u}]

omit [ChartedSpace ℂ U] in
lemma toll [ConnectedSpace S] (hp : Reg p)
    {v w : GeometricSystem ρ} [ConnectedSpace w.T] (D : Factor v w)
    {F G} (hf : v.Carries f F) (hg : w.Carries f G) :
    v.toll F = w.toll G := by
  have := hp.connected
  have : Nonempty X := Nonempty.map f inferInstance
  have W := hg.hold.comp_hol D.prolong.hol
  have eq : F = fun x => D.g x (G (D.cap x)) := by
    refine v.cap.dense.equalizer hf.hold.continuous ?_ ?_
    -- cf. hold_isometry in Arch; here just continuity.
    · exact continuous_twist D.lc W.continuous
    · funext t
      obtain ⟨x, h⟩ := hp.surj (v.b t)
      simp only [comp_apply, D.prolong.comm, hf.eq t x h.symm,
        hg.eq (D.map t) x ((D.comm t).trans h.symm), ← D.gauge t x h.symm]
      rfl
  have post : cost F = cost (G ∘ D.cap) :=
    eq.symm ▸ FieldRecovery.Arch.post W _ (D.lc.comp _) (fun x => (D.g x).isometry) D.maps
  have deg : fiberDegree v.b = fiberDegree D.map * fiberDegree w.b := by
    rw [← show w.b ∘ D.map = v.b from funext D.comm,
      w.finite.degree_comp D.finite, mul_comm]
  have hd := D.prolong.finiteHol D.finite
  have bf := QuotientCharts.branch_compact hd.hol hd.proper ⟨_, isCompact_univ, subset_univ _⟩
  have := w.cap.conn
  have pull : cost (G ∘ D.cap) = (fiberDegree D.map : ℝ≥0∞) * cost G := by
    refine FieldRecovery.Course.pull hd.hol ?_ hg.hold
    filter_upwards [bf.compl_mem_cofinite] with x hx
    exact ⟨hd.finite x, (hd.ncard hx).trans (D.prolong.degree D.finite)⟩
  unfold GeometricSystem.toll
  rw [post, pull, deg, Nat.cast_mul, ENNReal.mul_div_mul_left _ _
    (by exact_mod_cast D.finite.degree_pos.ne') (by simp)]

lemma law [Hoist] [IsSurface U] (hp : Reg p) (bh : Hol p) (c : Nonempty (Cap S))
    (hw : ∀ γ, WMap (ρ γ)) (hr : (range (ρ : deck p → X ≃ᵢ X)).Finite) :
    TrivializationCostLaw ρ := by
  have := hp.connected
  -- As in `Plummet`, `Reg.base_connected`.
  have := hp.surj.connectedSpace hp.cover.continuous
  obtain ⟨s, ⟨berth⟩, hker⟩ := kernel hp bh c hw hr
  have ind {f} {v w : GeometricSystem ρ} {F G} (h : v.Carries f F) (g : w.Carries f G) :
      v.toll F = w.toll G := by
    obtain ⟨H, hh⟩ := transfer c.some hp h berth.v
    have : ConnectedSpace berth.v.T := s.conn
    have aux {v : GeometricSystem ρ} {F} (h : v.Carries f F) : v.toll F = berth.v.toll H := by
      obtain ⟨t⟩ := v.nonempty
      obtain ⟨x, e⟩ := hp.surj (v.b t)
      obtain ⟨D, -⟩ := berth.factor hp v hker e.symm
      exact toll hp D h hh
    exact (aux h).trans (aux g).symm
  refine ⟨⟨berth.v⟩, compact hp bh, fun _ _ => from_overlook hp,
    fun _ => transfer c.some hp, fun _ => ind, ?_, ?_⟩
  · intro f v F _ h r ker
    obtain ⟨br⟩ := Berth.exists hp r ker hw
    obtain ⟨G, g⟩ := transfer c.some hp h br.v
    rw [QuotientCharts.card_deck r.b_reg]
    refine ⟨G, g.hold, fun x => ?_, ind g h⟩
    have val := g.eq (r.q x) x (r.comm x)
    rw [br.value] at val
    exact val
  · intro f r G e ker h val
    obtain ⟨br⟩ := Berth.exists hp r ker hw
    rw [QuotientCharts.card_deck r.b_reg]
    refine ⟨br.v, G, ⟨?_, h⟩, rfl⟩
    intro t x eq
    obtain ⟨γ, rfl⟩ := br.f.full t x eq
    change G (r.cap.ι _) = br.f.g _ x (f x)
    rw [br.f.value, val]
    exact e γ x

end

end TrivializationEstimates

theorem Cargo.of_prerequisites [Hoist] [FieldRecovery.Course.{u}] [FieldRecovery.Arch.{u,u}] : Cargo.{u} where
  law := TrivializationEstimates.law

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
