module

public import OAI.NumberTheory.Langlands.LatticeModifications.RatesSnow
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
public import OAI.NumberTheory.Langlands.Plaque.Geo.GeoLayers
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.TrajWindow
import OAI.NumberTheory.Langlands.Plaque.Geo.OK.DriftLayers

/-!
# Far detector stencils
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open Topology.Langlands

open FieldSetup Scope Quake MGL EN Real Filter _root_.Topology
open scoped Pointwise

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}

/-- Layers with prescribed archimedean mesh and shadow separation. -/
structure Stencil (P : l.geometry.Foot) (U : Set l.J) (V : Set (Offset S.n F))
    (tiny big : ℝ) (M : Set (Offset S.n F)) {N : ℕ}
    (Z : Fin N → Finset (Offset S.n F)) : Prop where
  sub (i) : (Z i : Set (Offset S.n F)) ⊆ M
  cover : ∀ x ∈ M, ∃ i, ∃ z ∈ Z i, z⁻¹ * x ∈ S.chart.cube tiny
  separate {d} (hd : d ∈ V) {i} {g g' : Z i} (hne : g ≠ g') {q : l.Quake} {s}
      {x y : q.Site s} :
    x.label = l.geometry.shift P.base (d * g.val) →
    y.label = l.geometry.shift P.base (d * g'.val) →
    Shield U big x y

def footprint (P : l.geometry.Foot) (V : Set (Offset S.n F)) : Set (AutoSpace S.n F) :=
  l.geometry.shift P.base '' (V * closure (P.mask : Set (Offset S.n F)))

variable [HaveLocale] [HaveTrajectory]

omit [HaveTrajectory] in
lemma footprint_compact (P : l.geometry.Foot) {V} (cv : IsCompact V) :
    IsCompact (footprint P V) := by
  let := l.action
  unfold footprint
  apply (cv.mul P.mask.property.compact).image
  change Continuous (Function.uncurry l.geometry.shift ∘
    fun h : Offset S.n F => (P.base, h))
  apply Continuous.comp
  · exact l.geometry_OK.continuous_shift
  · exact continuous_const.prodMk continuous_id

lemma shadow_self {U : Set l.J} (hU : 1 ∈ U) {r} (hr : 0 ≤ r)
    {q : l.Quake} {s} (x : q.Site s) : Site.Shadow U r x x :=
  ⟨1, hU, S.okLie.chart_ok.one_mem hr, by rw [x.window_one]; exact ⟨rfl,rfl⟩⟩

lemma shield_of_disjoint {U : Set l.J} (hU : 1 ∈ U) {r} (hr : 0 ≤ r)
    {q : l.Quake} {s} {x y : q.Site s}
    (h : letI := l.action
         Disjoint (l.geometry.shadow x.label (S.chart.cube r) U)
           (l.geometry.shadow y.label (S.chart.cube r) U)) :
    Shield U r x y := by
  let := l.action
  have mem {x z : q.Site s} (hx : Site.Shadow U r x z) :
      z.label ∈ l.geometry.shadow x.label (S.chart.cube r) U := by
    obtain ⟨w,h1,h2,h3⟩ := hx
    exact ⟨w, ⟨h2,h1,trivial⟩, h3.1⟩
  have sep z (hx : Site.Shadow U r x z) (hy : Site.Shadow U r y z) : False :=
    Set.disjoint_left.mp h (mem hx) (mem hy)
  exact ⟨fun hx => sep _ hx (shadow_self hU hr y), sep⟩

theorem drift_stencil {J : Subgroup l.J} (hJ : IsCO J)
    {U : Set l.J} (h1 : 1 ∈ U) (hU : IsCompact U) {b} (hb : 0 < b) :
    ∃ C > 0, ∀ {P : l.geometry.Foot}, l.Reads J P →
      ∃ V ∈ 𝓝 1, IsCompact V ∧ ∀ᶠ r in 𝓝[>] 0,
        ∀ a ∈ Set.Ioc (0:ℝ) 1, ∀ N : ℕ, C ≤ N * a^S.g →
          ∀ M ⊆ closure (P.mask : Set (Offset S.n F)),
            ∃ Z : Fin N → Finset (Offset S.n F),
              Stencil P U V (a*r) (b*r) M Z ∧ ∀ i, ((Z i).card:ℝ) * r^S.g ≤ C := by
  let := l.action
  obtain ⟨C,hC,h⟩ := l.geometry_OK.drift_layers S.okLie.chart_ok hJ hU hb
  refine ⟨C,hC,?_⟩
  intro P hP
  obtain ⟨U,hU,h⟩ := h hP
  obtain ⟨u,hu,ho,h1'⟩ := mem_nhds_iff.mp hU
  obtain ⟨V,cv,hV,sub⟩ := exists_compact_subset ho h1'
  refine ⟨V,mem_interior_iff_mem_nhds.mp hV,cv,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with r h hr a ha n hn A hA
  obtain ⟨Z,cov,hZ⟩ := h ha hn A hA
  refine ⟨Z,⟨fun i => (hZ i).1,cov,?_⟩,fun i => (hZ i).2.1⟩
  intro d hd i g g' ne q s x y hx hy
  refine shield_of_disjoint h1 (mul_pos hb hr).le ?_
  rw [hx,hy]
  exact (hZ i).2.2 d (hu (sub hd)) g.2 g'.2 (Subtype.coe_injective.ne ne)

theorem snow_stencil {J : Subgroup l.J} (hJ : IsCO J)
    {U : Set l.J} (h1 : 1 ∈ U) (hU : IsCompact U) {a b} (ha : 0 < a) (hb : 0 < b) :
    ∃ N : ℕ, 0 < N ∧
      ∀ {P : l.geometry.Foot}, l.Reads J P → ∃ V ∈ 𝓝 1, IsCompact V ∧
        ∀ᶠ m in comap Micro.M atTop,
          ∀ A ⊆ closure (P.mask : Set (Offset S.n F)),
          ∃ Z : Fin N → Finset (Offset S.n F),
            Stencil P U V (a * m.rowScale true) (b * m.rowScale true) A Z ∧
            ∀ i, ((Z i).card:ℝ) ≤ pot m.M 0.0001 := by
  obtain ⟨M,hM,h⟩ := drift_stencil hJ h1 hU hb
  have hp := pow_pos (lt_min ha zero_lt_one) S.g
  obtain ⟨N,hN⟩ := exists_nat_gt (M / min a 1 ^ S.g)
  have hN' := (div_pos hM hp).trans hN
  refine ⟨N, by exact_mod_cast hN', ?_⟩
  intro P hP
  obtain ⟨V,hV,c,h⟩ := h hP
  refine ⟨V,hV,c,?_⟩
  filter_upwards [Micro.scale_lim.eventually h, Micro.scale_count S.g M hM] with m h cnt
  intro A hA
  obtain ⟨Z,hZ,cheap⟩ := h _ ⟨lt_min ha one_pos,min_le_right ..⟩ N
    ((div_le_iff₀ hp).mp hN.le) A hA
  refine ⟨Z,{ hZ with cover := ?_ }, fun i => le_of_mul_le_mul_right ((cheap i).trans cnt)
    (pow_pos (m.rowScale_pos _) _)⟩
  intro x hx
  obtain ⟨i,z,hz,h⟩ := hZ.cover x hx
  exact ⟨i,z,hz,S.chart.cube_mono
    (mul_le_mul_of_nonneg_right (min_le_left ..) (m.rowScale_pos _).le) h⟩

theorem SnowLaw.frostLaw {t : Tuner} (h : SnowLaw l t) : FrostLaw l t := by
  intro a s C hC o n k J hc ho
  obtain ⟨B,hB⟩ := (hC.image continuous_norm).bddAbove
  obtain ⟨U,h1,hU,law⟩ := h n B
  obtain ⟨big,hbig,η,hη,b,hb,law⟩ := law a s C hC o
  obtain ⟨N,hN,stencil⟩ := snow_stencil (J := J) ⟨hc,ho⟩ h1 hU hb hbig
  have pos := Coal.factor_pos S.clock k
  refine ⟨Coal.factor S.clock k / N * η, by positivity, b, hb, N, hN, ?_⟩
  intro x D hD P hP
  obtain ⟨V,hV,cv,stencil⟩ := stencil hP
  refine ⟨V,hV,?_⟩
  filter_upwards [law _ (hD.union (footprint_compact P cv)), stencil,
    Micro.scale_cold _ hbig] with m law stencil scale
  intro hk w leaf h_worker h_chip loss r
  let H : Crew w ⟨k,hk⟩ x N true :=
    ⟨leaf true, leaf false, h_chip _, h_chip _, h_worker _, h_worker _, by positivity⟩
  let T := H.tray S.clock
  have hp : loss = T.mass * η := by
    rw [H.mass]
    change Coal.factor S.clock k / N * η * x.width = Coal.factor S.clock k * x.width / N * η
    ring
  refine ⟨T, ?_, H.fits _ (by simp), ?_, ?_, ?_⟩
  · rintro ⟨v,j⟩
    refine ⟨?_,rfl,(m.recut_bounds j.val.2).1,j.2.le⟩
    rcases v with _ | v
    · exact ⟨true,rfl⟩
    · exact ⟨false,rfl⟩
  · rw [H.mass, Coal.amount, mul_div_cancel₀ _ (by positivity)]
    exact mul_le_of_le_one_left x.width_pos.le (min_le_left ..)
  · intro R hire g i layout
    rw [hp, ← layout.mass]
    exact law.1 hire g i
  · intro M hM
    obtain ⟨Z, Zok, cheap⟩ := stencil M hM
    refine ⟨Z,Zok.cover,fun y => ⟨Zok.sub y, cheap y, ?_⟩⟩
    intro R hire g i layout d hv K G A Q hQ q hq c hc I _ φ x hx f hf δ hd
    have := law.2 c hc (hB ⟨_,hc,rfl⟩) (H.blend layout) hQ hq
      (fun j ↦ Or.inr ⟨_, Set.mul_mem_mul hv (hM (Zok.sub y (φ j).2)), (hx j).symm⟩)
      (fun {j j'} ne => Zok.separate hv (φ.injective.ne ne) (hx j) (hx j'))
      hf (by rw [hp, layout.mass]) hd
    obtain ⟨left,right⟩ := this
    exact ⟨left, fun he hD hF => right he (Or.inl hD) (fun j w _ hd hc =>
      ⟨rfl, hF j w (S.chart.cube_mono scale hd) hc⟩)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
