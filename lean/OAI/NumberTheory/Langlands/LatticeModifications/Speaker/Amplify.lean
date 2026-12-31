module
public import OAI.NumberTheory.Langlands.LatticeModifications.Speaker.Speaker
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajLaw
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Quota
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedGrowth
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Wool
import OAI.NumberTheory.Langlands.Tiling

/-! Audibility through a station era. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Speaker
open Supply FieldSetup Real _root_.Filter _root_.Topology

variable {I : Type} {U : UFrame I} {A : Badges}

private lemma decay {mm : I → Micro} (hm : BigMicro U mm) :
    Tendsto (fun i => (mm i).peak⁻¹ * Fintype.card (mm i).Leaf) U.f (𝓝 (0:ℝ)) := by
  have card : ∀ᶠ i in U.f, 0 < (Fintype.card (mm i).Leaf : ℝ) ∧
      (Fintype.card (mm i).Leaf : ℝ) ≤ 3 * (mm i).lg :=
    Eventually.of_forall fun i => ⟨by positivity, Micro.card_leaf_le _⟩
  apply tendsto_order.2
  constructor
  · intro b hb
    exact Eventually.of_forall fun _ => lt_of_lt_of_le hb (by positivity)
  · intro b hb
    growth unfold [Micro.peak, Micro.nu] [hm.scale,card,hb]

private lemma coarse {mm : I → Micro} (hm : BigMicro U mm) (C : ℝ) :
    ∀ᶠ i in U.f, C ≤ (mm i).coarse := by
  growth unfold [Micro.coarse,Micro.bandwidth] [hm.scale]

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {B : Backdrop}
  [GenericKit.{0}] [VelocityKit.{0}] {o : Outpost B}

public lemma amplifies [HaveTrajectory] (l : S.Scope o.p) (y : ℕ → S.QuakeShape)
    (air : ∀ x, ∀ᶠ m in comap Micro.M atTop, o.vox.OnAir S.chassis x m) :
    Amplifies o l y := by
  intro I U A e e₀ z hv n D ε hε
  let mm b i := zoomMicro (z i b)
  have big : ∀ b ∈ A, BigMicro U (mm b) := hv.flight.big
  have jit : Tendsto (fun i => jitter A (z i)) U.f (𝓝 0) := by
    simpa [jitter, mm] using tendsto_finsetSum Finset.univ
      (fun (b : A) _ => decay (big b b.prop))
  have h : ∀ᶠ i in U.f, ∀ b ∈ A,
      D ≤ (mm b i).M ∧ o.vox.OnAir S.chassis b.chip (mm b i) ∧
      ∀ {Z} (P : (e i).venue.Pose Z), (e i).Allows (A.withZoom (z i)) n P →
        ∀ (hs : b.slot ∈ Z) j, (P.songs (e i).sched b hs (mm b i) j).Clear := by
    apply (Finset.eventually_all A).mpr
    intro b hb
    have hm := big b hb
    have mt : Tendsto (mm b) U.f (comap Micro.M atTop) := tendsto_comap_iff.mpr hm
    have rp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
    obtain ⟨r,hr,hK⟩ := (rp.and
      (S.okLie.chart_ok.toLocal.compact_cube.filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨N,hN⟩ := l.tier_offset n hK
    let t := e₀.colors b.col
    have tt : Tendsto (fun i => (e i).colors b.col) U.f (𝓝 t) := hv.s.color b hb
    obtain ⟨C,_,c⟩ := l.heights.song_bound (‖t‖ + 1) N
    have ord : ∀ᶠ i in U.f,
        Ordered o.p (y b.slot) ((e i).side b.col) ((e i).colors b.col) := by
      obtain ⟨h₁,h₂⟩ := hv.strict b hb
      filter_upwards [hv.s.side b hb,tt.eventually (h₁.eventually.and h₂.eventually)] with i hs ho
      change (e i).side b.col = _ at hs
      rw [hs]
      exact ho
    filter_upwards [mt.eventually (air b.chip),
      (show Tendsto _ _ _ from hm).eventually (eventually_ge_atTop D), ord, coarse hm C,
      ((hm.side_small b.chip).mono_right nhdsWithin_le_nhds).eventually (ge_mem_nhds hr),
      tt.norm.eventually (ge_mem_nhds (lt_add_one _))] with i air' hd ord' hc hside ht
    refine ⟨hd,air',?_⟩
    intro Z P hp hs j row
    let x := (P.pair ⟨_,hs⟩).offset (P.offset b)
    have ho : P.offset b ∈ S.chart.cube r :=
      S.chart.cube_mono hside (hp.2 (b,z i b) (Finset.mem_image_of_mem _ hb))
    have hx : x.Tier N := hN _ (hp.1 _) _ ho
    exact ⟨l.kinematics.song_sane _ (subset_closure ord') _ _ _,
      (c x hx ht _ _ _ _).mono hc⟩
  have jt : Tendsto (fun i => 100 * jitter A (z i)) U.f (𝓝 0) := by
    simpa using jit.const_mul 100
  filter_upwards [jt.eventually (ge_mem_nhds (lt_min hε zero_lt_one)), h] with i j hi
  intro Z P hp
  refine ⟨j,fun b hb => ?_⟩
  obtain ⟨hd,a,g⟩ := hi b hb
  exact ⟨hd,a,g _ hp⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Speaker
