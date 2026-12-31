module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Projection
public import OAI.NumberTheory.Langlands.LatticeModifications.Feedback
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajLaw
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology
import OAI.NumberTheory.Langlands.LatticeModifications.Cased
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Wool
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedGrowth
import OAI.NumberTheory.Langlands.Tiling

/-!
# Uniform through a season

Choose a compact color range, a slightly enlarged tier for some compact
offset ranges, and bound all songs used at customers in this tier.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

open Terrain Supply Rates _root_.Filter _root_.Topology EN

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {b : Col} {f : Face} {t : Tuner}
  {D : Dress} {m : Micro}

namespace Antenna

open FieldSetup Scope Quake

variable [GenericKit.{0}] (a : Antenna S B b f t)

structure Airspace where
  colors : Set S.clock.Color
  compact : IsCompact colors
  ordered : ∀ y ∈ colors, Ordered a.o.p a.s.shape false y
  ceiling : ℝ
  norm : ∀ y ∈ colors, ‖y‖ ≤ ceiling
  θ : ℝ
  pos : 0 < θ
  le : θ ≤ 1
  speed : ∀ y ∈ colors, ∀ v j, θ * S.clock.speed (S.dial y v).color j ≤ a.s.blot.w j
  often : ∀ᶠ i in a.s.U.f, ∀ c ∈ a.s.f, (a.s.T i).colors c ∈ colors

open Real

omit [GenericKit] in
private lemma wiggle (y : S.clock.Color) (j) (b : Bool) :
    1 / 2 ≤ S.clock.wiggleScale y j b := by
  have h : S.clock.slack y j ≤ 1 / 2 := by
    unfold ClockData.slack
    gcongr
    exact max_le zero_le_one ((min_le_left ..).trans (sub_le_self _ (exp_pos _).le))
  have hp : 0 ≤ S.clock.slack y j := by unfold ClockData.slack; positivity
  unfold ClockData.wiggleScale
  split <;> linarith

omit [GenericKit] in
lemma dial_speed {B' : ℝ} (y : S.clock.Color) (h : ‖y‖ ≤ B') (v i) :
    S.clock.speed (S.dial y v).color i ≤ 2 * exp B' := by
  let j := S.clock.onset i
  have norm : -B' ≤ y j := (abs_le.mp ((norm_le_pi_norm y j).trans h)).1
  have he := exp_le_exp.mpr norm
  have eq : (S.dial y v).color = S.clock.variantColor y v := by
    unfold FieldSetup.dial; split <;> rfl
  rw [eq]
  have le : exp (-B') / 2 ≤ exp (S.clock.variantColor y v j) := by
    have h' := (half_le_self (exp_pos (-B')).le).trans he
    rcases v with _|⟨⟨k,b⟩|v⟩
    · exact h'
    · change _ ≤ exp (S.clock.wiggle y k b j)
      unfold ClockData.wiggle
      split
      · next e =>
        subst k
        rw [exp_add, exp_log (lt_of_lt_of_le (by norm_num) (wiggle ..)), div_eq_mul_one_div]
        gcongr
        exact wiggle ..
      · exact h'
    · exact h'
  change (exp (S.clock.variantColor y v j))⁻¹ ≤ _
  rw [← one_div]
  exact (one_div_le_one_div_of_le (by positivity) le).trans (by
    rw [one_div, inv_div, exp_neg, div_inv_eq_mul])

lemma airspace : Nonempty a.Airspace := by
  let ok := Ordered a.o.p a.s.shape false
  have sector (c : a.s.f) : ∃ K, IsCompact K ∧ (∀ y ∈ K, ok y) ∧
      ∀ᶠ i in a.s.U.f, (a.s.T i).colors c ∈ K := by
    have slot : c.val.1 = a.s.j := by
      have : c.val.1 ∈ a.s.f.slots := Finset.mem_image_of_mem _ c.2
      simpa [a.s.slots] using this
    have ord : ok (a.s.t.colors c) := by
      have := a.s.climate.chamber c c.2
      rwa [a.s.side c slot,slot] at this
    obtain ⟨W,hW,ho,h⟩ := mem_nhds_iff.mp (ord.1.eventually.and ord.2.eventually)
    obtain ⟨K,hK,h,sub⟩ := exists_compact_subset ho h
    exact ⟨K,hK,fun _ hy => hW (sub hy),
      (a.s.climate.colors c c.2).eventually (mem_interior_iff_mem_nhds.mp h)⟩
  choose K compact ord ev using sector
  have comp := isCompact_iUnion compact
  obtain ⟨C,hC⟩ := (comp.image continuous_norm).bddAbove
  have le y (hy : y ∈ ⋃ i, K i) : ‖y‖ ≤ C := hC ⟨y,hy,rfl⟩
  have tiny : ∀ᶠ θ in 𝓝[>] (0:ℝ), ∀ j, θ ≤ a.s.blot.w j / (2 * exp C) :=
    eventually_all.mpr fun j => (ge_mem_nhds
      (div_pos (a.s.native.pos j) (by positivity))).filter_mono nhdsWithin_le_nhds
  obtain ⟨θ,hθ,h0,h1⟩ := (tiny.and
    (eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one))).exists
  refine ⟨⟨_,comp,?_,C,le,θ,h0,h1,?_,?_⟩⟩
  · intro y hy
    obtain ⟨i,h⟩ := Set.mem_iUnion.mp hy
    exact ord i y h
  · intro y hy v j
    exact (mul_le_mul_of_nonneg_left (dial_speed y (le y hy) v j) h0.le).trans
      ((le_div_iff₀ (by positivity)).mp (hθ j))
  · filter_upwards [eventually_all.mpr ev] with i hi c hc
    exact Set.mem_iUnion.mpr ⟨_,hi ⟨c,hc⟩⟩

lemma focus_tier : ∃ n, ∀ᶠ i in a.s.U.f, ∀ c, a.On i c → (a.focus c).Tier n := by
  obtain ⟨K,hK,h1⟩ := exists_compact_mem_nhds (1 : Offset S.n F)
  have ca : Continuous a.s.blot.addr := by unfold Blot.addr; fun_prop
  obtain ⟨n,h⟩ := S.levels.exists_superset_of_isCompact (hK.image ca)
  obtain ⟨b,hb,hl⟩ := a.s.light.near
  obtain ⟨m,hm⟩ := a.s.root.exists_bounded
  refine ⟨max m.toNat n,?_⟩
  filter_upwards [hl,a.still.eventually (eventually_mem_set.mpr h1)] with i hi hd c hc
  obtain ⟨z,hz,s⟩ := hi
  rw [hc.1] at hz
  obtain rfl := Option.some_inj.mp hz
  exact ⟨S.levels.subset (le_max_right ..) (h ⟨_,hd,hc.2.symm⟩),
    (a.focus c).alsoBounded ((s.bounded_iff hb).mp (hm.weaken (by omega)))⟩

/-- In a given year/dress, a single tier includes customers and detectors. -/
structure Reach (h : a.s.Wears D) (K : Set (Offset S.n F)) (n : ℕ) (i : a.I) : Prop where
  crowd : ∀ d > (0:ℝ), ∀ x ∈ a.crowd D i d, a.s.r.Allows D.hull n i x
  lamp : ∀ c, a.On i c → ∀ g ∈ K, a.s.r.Allows D.hull n i (a.lamp c h g)

lemma reach [HaveTrajectory] {K : Set (Offset S.n F)} (hK : IsCompact K) :
    ∃ n, ∀ {D} (h : a.s.Wears D), ∀ᶠ i in a.s.U.f, a.Reach h K n i := by
  obtain ⟨n,hn⟩ := a.s.light.cased a.s.native
  obtain ⟨m,hm⟩ := a.focus_tier
  obtain ⟨N,hN⟩ := a.l.tier_offset m hK
  refine ⟨max n N,?_⟩
  intro D h
  filter_upwards [hn,hm] with i hn hm
  have eq (k : D.hull.slots) : k = h.slot := Subtype.ext
    (show k.val = a.s.j by simpa [h.hull] using k.prop)
  constructor
  · intro d hd x hx
    refine ⟨fun k => ?_,hx.2⟩
    rw [eq k]
    exact (hn d hd _ hx.1.choose_spec).mono (le_max_left ..)
  · intro c hc g hg
    refine ⟨fun k => ?_, fun b _ =>
      (S.okLie.chartAt_ok (a.s.r.x b).style).one_mem (Chip.side_pos ..).le⟩
    rw [eq k]
    exact (hN _ (hm c hc) g hg).mono (le_max_right ..)

lemma big (h : a.s.Wears D) : BigMicro a.s.U (a.s.m D) :=
  h.valid.flight.big D.a (D.keep_sub D.a_keep)

lemma small_offsets [HaveTrajectory] (h : a.s.Wears D) {V}
    (hv : V ∈ 𝓝 (1 : Offset S.n F)) :
    ∀ᶠ i in a.s.U.f, ∀ {n} {x}, a.s.r.Allows D.hull n i x → ∀ b ∈ D.hull, x.offset b ∈ V := by
  have near b := (S.okLie.chartAt_ok (a.s.r.x b).style).near_cube (eventually_mem_set.mpr hv)
  filter_upwards [(D.hull.eventually_all).mpr (fun b hb =>
    (((h.valid.flight.big b hb).side_small (a.s.r.x b)).mono_right nhdsWithin_le_nhds).eventually
      (near b))] with i hi n x hx b hb
  exact hi b hb _ (hx.inside b hb)

lemma late (h : a.s.Wears D) :
    Tendsto (a.s.m D) a.s.U.f (comap Micro.M atTop) :=
  tendsto_comap_iff.mpr (a.big h)

lemma coarse (h : a.s.Wears D) (C : ℝ) :
    ∀ᶠ i in a.s.U.f, C ≤ (a.s.m D i).coarse := by
  have hm := a.big h
  growth unfold [Micro.coarse, Micro.bandwidth] [hm.scale]

lemma hot [HaveTrajectory] (n : ℕ) :
    ∃ C, ∀ {D}, a.s.Wears D → ∀ᶠ i in a.s.U.f, ∀ x, a.s.r.Allows D.hull n i x →
      ∀ j r, (a.s.music D i x j r).Hot C := by
  obtain ⟨A⟩ := a.airspace
  obtain ⟨K,hK,h1⟩ := exists_compact_mem_nhds (1 : Offset S.n F)
  obtain ⟨N,hN⟩ := a.l.tier_offset n hK
  obtain ⟨C,_,bound⟩ := a.l.heights.song_bound A.ceiling N
  refine ⟨C,?_⟩
  intro D h
  filter_upwards [A.often, a.small_offsets h h1] with i ho sm x hx j r
  let b := j.1.val
  have hb := D.price_sub j.1.prop
  let k : D.hull.slots := ⟨b.slot,Finset.mem_image_of_mem _ hb⟩
  let y := (x.pair k).offset (x.offset b)
  have e : b.col.1 = a.s.j := by
    change k.val = a.s.j
    simpa [h.hull] using k.prop
  have hc : b.col ∈ a.s.f := by
    rw [← h.face, ← D.toLivery.hull_face]
    exact Finset.mem_image_of_mem _ hb
  have ord : Ordered a.o.p ((a.s.r.v i).quake k).shape ((a.s.T i).side b.col)
      ((a.s.T i).colors b.col) := by
    change Ordered _ (a.s.y b.col.1) _ _
    rw [a.s.sideT i _ e,e]
    exact A.ordered _ (ho _ hc)
  exact ⟨a.l.kinematics.song_sane _ (subset_closure ord) _ _ _,
    bound y (hN _ (hx.tier k) _ (sm hx b hb)) (A.norm _ (ho _ hc)) _ _ _ _⟩


theorem sound_cond [VelocityKit.{0}] [FeedbackKit] [HaveTrajectory] (ha : a.Backed) :
    a.SoundWaves := by
  obtain ⟨f,_,hf,incl⟩ := ha
  intro D h n
  obtain ⟨C,hot⟩ := a.hot n
  filter_upwards [hot h, a.coarse h C, eventually_all.mpr (fun b : D.price =>
    (a.late h).eventually (FeedbackKit.feedback f hf S.chassis b.val.chip))]
    with i hot high air x hx
  have clear j : (a.s.music D i x j).Clear :=
    fun r => ⟨(hot x hx j r).1, (hot x hx j r).2.mono high⟩
  have taut : (a.s.stock D i).Taut (a.ear i).vox (a.s.music D i x) :=
    fun j => (air j.1 (incl i)).taut (clear j)
  exact ⟨taut,fun {P} => ⟨taut,fun j => clear (P.hire.leaf j) (P.hire.row j)⟩⟩

end Antenna
end OAI.NumberTheory.Langlands.LatticeModifications.Point
