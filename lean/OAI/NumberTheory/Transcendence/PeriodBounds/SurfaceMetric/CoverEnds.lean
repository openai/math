module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SurfaceCap
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.KernelCovers
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Sector
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveDisks
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# The ends of a finite cover

For *Arithmetic estimates* compactifications.

Adapt `MarkedSystems.Puiseux.Sector` (see also credits there):
in particular, we extract/adapt ingredients inline in its
`lifts_after_pow` proof into API for the **type** of all lifts
from the sector, needed to parametrize all lifted punctured disks.
Then each lift has a least period, giving an injective parametrization;
we use this for lifted Tiles of ends upstairs.
This proves finite covers have caps. Then the roof constructions
follow readily by DeckQuotients, etc.; we assemble Hoist.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.EndsOfCover

open MarkedSystems.Puiseux
open Set Function Topology

variable {r : ℝ}
open LaurentSeries (punctured)

section Sector

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]

abbrev DigitBand (p : B → A) (u : C(punctured r, A)) :=
  {f : C(sector r, B) // p ∘ f = u.comp lid}

variable {p : B → A} {u : C(punctured r, A)}

@[expose] def shift (x : DigitBand p u) : DigitBand p u :=
  ⟨x.val.comp skyStep, funext fun z =>
    (congrFun x.prop (skyStep z)).trans (congrArg u (lid_skyStep z))⟩

lemma shift_iterate (x : DigitBand p u) (n : ℕ) (z : sector r) :
    (shift^[n] x).val z = x.val (skyStep^[n] z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply, ← ih]; rfl

lemma descend (hr : 0 < r) (x : DigitBand p u) (e : ℕ+) (he : shift^[(e : ℕ)] x = x) :
    ∃ g : C(punctured (rootRad r e), B),
      (∀ y, g (lid y) = x.val (scale hr e y)) ∧ ∀ t, p (g t) = u (radPow hr e t) := by
  let F := x.val.comp (scale hr e)
  have st y : F (skyStep y) = F y := by
    rw [ContinuousMap.comp_apply, scale_step, ← shift_iterate, he]
    rfl
  have d : FactorsThrough F lid := fun _ _ => descends F st _ _
  let g := isQuotientMap_lid.lift F d
  have eq y : g (lid y) = F y := DFunLike.congr_fun (isQuotientMap_lid.lift_comp F d) _
  refine ⟨g, eq, fun t => ?_⟩
  obtain ⟨y, rfl⟩ := surj_lid t
  rw [eq, ← lid_scale]
  exact congrFun x.prop _

lemma sky_surj : Surjective (skyStep (r := r)) := by
  intro z
  refine ⟨⟨z - 1, ?_⟩, Subtype.ext (sub_add_cancel _ _)⟩
  change ‖q _‖ < _
  rw [← q_add_one, sub_add_cancel]
  exact z.prop

lemma shift_injective : Injective (shift (p := p) (u := u)) := by
  intro x y eq
  refine Subtype.ext (ContinuousMap.ext fun z => ?_)
  obtain ⟨z,rfl⟩ := sky_surj z
  exact congrArg (fun w : DigitBand p u => w.val z) eq

@[expose] def peg (z : sector r) (x : DigitBand p u) : p ⁻¹' {u (lid z)} :=
  ⟨x.val z, congrFun x.prop z⟩

variable (hr : 0 < r) (hp : IsCoveringMap p)
include hr hp

lemma unique (z : sector r) : Injective (fun x : DigitBand p u => x.val z) := by
  have := sector_simplyConnected hr
  intro x y h
  exact Subtype.ext (DFunLike.coe_injective (hp.eq_of_comp_eq x.val.continuous y.val.continuous
    (x.prop.trans y.prop.symm) z h))

lemma peg_bijective (z : sector r) : Bijective (peg (p := p) (u := u) z) := by
  refine ⟨fun _ _ h => unique hr hp z (congrArg Subtype.val h), fun b => ?_⟩
  have := sector_simplyConnected hr
  obtain ⟨f, fx, fp⟩ := (hp.existsUnique_continuousMap_lifts (u.comp lid) z b b.prop).exists
  exact ⟨⟨f,fp⟩, Subtype.ext fx⟩

lemma finite (hf : ∀ a, (p ⁻¹' {a}).Finite) : Finite (DigitBand p u) := by
  obtain ⟨z⟩ := (sector_nonempty hr).to_subtype
  have := (hf (u (lid z))).to_subtype
  exact Finite.of_injective _ (peg_bijective hr hp z).1

lemma total (b : B) (hb : p b ∈ range u) : ∃ x : DigitBand p u, b ∈ range x.val := by
  obtain ⟨t,ht⟩ := hb
  obtain ⟨z,rfl⟩ := surj_lid t
  obtain ⟨x,e⟩ := (peg_bijective (u := u) hr hp z).2 ⟨b,ht.symm⟩
  exact ⟨x, z, congrArg Subtype.val e⟩

omit hr hp in
private lemma q_fiber (z w : ℂ) : q z = q w ↔ ∃ k : ℤ, z = w + k := by
  rw [q_eq]
  simpa using OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve.param_eq (n := 1) (z := z) (w := w)

variable (hu : Injective u)
include hu

/-- If ribbons meet, the two arguments and the ribbons are translates.
Use a symmetric choice of witness to work with nat powers. -/
private lemma meet (x y : DigitBand p u) (z w : sector r) (eq : x.val z = y.val w) :
    (∃ n : ℕ, (z : ℂ) = w + n ∧ shift^[n] x = y) ∨
    (∃ n : ℕ, (w : ℂ) = z + n ∧ shift^[n] y = x) := by
  have aux (x y : DigitBand p u) (z w : sector r) (eq : x.val z = y.val w)
      (n : ℕ) (h : (z : ℂ) = w + n) : shift^[n] x = y := by
    apply unique hr hp w
    have e : skyStep^[n] w = z := Subtype.ext ((coe_skyStep_iterate _ _).trans h.symm)
    beta_reduce
    rw [shift_iterate, e]
    exact eq
  have : lid z = lid w :=
    hu ((congrFun x.prop z).symm.trans ((congrArg p eq).trans (congrFun y.prop w)))
  obtain ⟨k,h⟩ := (q_fiber z w).mp (congrArg Subtype.val this)
  rcases k with n|n
  · have h' : (z : ℂ) = w + n := by simpa using h
    exact Or.inl ⟨_, h', aux x y z w eq _ h'⟩
  · have h' : (w : ℂ) = z + n.succ := by rw [h]; simp; ring
    exact Or.inr ⟨_, h', aux y x w z eq.symm _ h'⟩

lemma range_eq (x y : DigitBand p u) (h : ¬ Disjoint (range x.val) (range y.val)) :
    range x.val = range y.val := by
  have e (x : DigitBand p u) (n : ℕ) : range (shift^[n] x).val = range x.val := by
    rw [show ⇑(shift^[n] x).val = x.val ∘ skyStep^[n] from funext (shift_iterate x n)]
    exact (sky_surj.iterate n).range_comp _
  obtain ⟨_, ⟨z, rfl⟩, w, h⟩ := not_disjoint_iff.mp h
  rcases meet hr hp hu x y z w h.symm with ⟨n,-,rfl⟩|⟨n,-,rfl⟩ <;> rw [e]

omit hp hu in
private lemma surj_scale (e : ℕ+) : Surjective (scale hr e) := by
  intro z
  refine ⟨⟨z / (e : ℕ), (punctured_q_div e z.prop).2⟩, Subtype.ext ?_⟩
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr e.pos.ne')

lemma parametrize [Finite (DigitBand p u)] (x : DigitBand p u) :
    ∃ (e : ℕ+) (g : C(punctured (rootRad r e), B)),
      Injective g ∧ range g = range x.val ∧ ∀ t, p (g t) = u (radPow hr e t) := by
  let e : ℕ+ := ⟨_, minimalPeriod_pos_of_mem_periodicPts
    (shift_injective.mem_periodicPts x)⟩
  obtain ⟨g, comp, law⟩ := descend hr x e (isPeriodicPt_minimalPeriod _ _)
  refine ⟨e, g, ?_, ?_, law⟩
  · intro a b eq
    obtain ⟨z,rfl⟩ := surj_lid a
    obtain ⟨w,rfl⟩ := surj_lid b
    rw [comp, comp] at eq
    have f (z w : sector (rootRad r e)) (n : ℕ)
        (h : (scale hr e z : ℂ) = scale hr e w + n) (hn : shift^[n] x = x) :
        lid z = lid w := by
      obtain ⟨m, rfl⟩ := show (e : ℕ) ∣ n from isPeriodicPt_iff_minimalPeriod_dvd.mp hn
      apply Subtype.ext
      apply (q_fiber z w).mpr
      refine ⟨m, mul_right_cancel₀ (show ((e : ℕ) : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr e.pos.ne') ?_⟩
      rw [add_mul, Int.cast_natCast, mul_comm (m : ℂ), ← Nat.cast_mul]
      exact h
    rcases meet hr hp hu _ _ _ _ eq with ⟨n,h,hn⟩ | ⟨n,h,hn⟩
    · exact f _ _ _ h hn
    · exact (f _ _ _ h hn).symm
  · have : g ∘ lid = x.val ∘ scale hr e := funext comp
    rw [← surj_lid.range_comp g, this, (surj_scale hr e).range_comp]

end Sector

open CoverCompactification Filter

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T] {p : T → S}

lemma punct_one : punctured 1 = rond := LaurentSeries.punctured_eq 1

lemma open_rond : IsOpen rond := punct_one ▸ LaurentSeries.isOpen_punctured

structure Over (p : T → S) (d : Tile S) (c : Tile T) (e : ℕ+) : Prop where
  dom : c.source = rond
  map : ∀ z ∈ c.source, z ^ (e : ℕ) ∈ d.source
  eqn : ∀ z ∈ c.source, p (c z) = d (z ^ (e : ℕ))

lemma sheets [IsSurface S] [IsSurface T]
    (hp : IsCoveringMap p) (hf : ∀ a, (p ⁻¹' {a}).Finite) (hol : Hol p)
    (d : Tile S) (hd : d.source = rond) :
    ∃ (J : Type) (_ : Finite J) (c : J → Tile T) (e : J → ℕ+),
      (∀ j, Over p d (c j) (e j)) ∧ Pairwise (fun i j => Disjoint (c i).target (c j).target) ∧
      p ⁻¹' d.target = ⋃ j, (c j).target := by
  have hd' : d.source = punctured 1 := hd.trans punct_one.symm
  let u : C(punctured 1, S) := ⟨_, (hd' ▸ d.continuousOn).domRestrict⟩
  have hu : Injective u := (hd' ▸ d.injOn).injective
  have hr : (0 : ℝ) < 1 := zero_lt_one
  have := finite (u := u) hr hp hf
  let R (x : DigitBand p u) := range x.val
  choose x hx using fun j : range R => j.prop
  have make (y : DigitBand p u) : ∃ c e, Over p d c e ∧ c.target = R y := by
    obtain ⟨e,g,ig,rg,law⟩ := parametrize hr hp hu y
    let D := punctured (rootRad 1 e)
    have dr : D = rond := by simp [D, rootRad, punct_one]
    have o : IsOpen D := dr.symm ▸ open_rond
    obtain ⟨z⟩ := (sector_nonempty hr).to_subtype
    let f := extend Subtype.val g (fun _ => y.val z)
    have fe : D.domRestrict f = g := funext fun t =>
      Subtype.val_injective.extend_apply g (fun _ => y.val z) t
    have cont : ContinuousOn f D := continuousOn_iff_continuous_domRestrict.mpr (fe.symm ▸ g.continuous)
    have inj : InjOn f D := injOn_iff_injective.mpr (fe.symm ▸ ig)
    have into (w) (hw : w ∈ D) : w ^ (e : ℕ) ∈ d.source :=
      hd'.symm ▸ (radPow hr e ⟨w, hw⟩).prop
    have eqn (w) (hw : w ∈ D) : p (f w) = d (w ^ (e : ℕ)) :=
      (congrArg p (congrFun fe ⟨w, hw⟩)).trans (law _)
    have h (w) (hw : w ∈ D) : HolAt f w := by
      refine FiniteSurfaceMaps.holAt_cancel (cont.continuousAt (o.mem_nhds hw)) (hol _) ?_ ?_
      · obtain ⟨_,ho,hm,hi⟩ := hp.isLocalHomeomorph.isLocallyInjective (f w)
        exact ⟨_,ho.mem_nhds hm,hi⟩
      · have a : HolAt (fun z : ℂ => z ^ (e : ℕ)) w :=
          holAt_iff_analyticAt.mpr (analyticAt_id.pow _)
        exact ((d.hol (into w hw)).comp w a).congr_of_eventuallyEq
          ((o.eventually_mem hw).mono eqn)
    refine ⟨Tile.ofInjOn f D o inj h, e, ?_, ?_⟩
    · constructor <;> simp only [Tile.ofInjOn_source, Tile.coe_ofInjOn] <;> assumption
    · rw [← OpenPartialHomeomorph.image_source_eq_target, Tile.ofInjOn_source,
        Tile.coe_ofInjOn, ← range_domRestrict, fe, rg]
  choose c e down targ using fun j => make (x j)
  have targ' (j) : (c j).target = j.val := (targ j).trans (hx j)
  have ru : range u = d.target := by
    rw [← d.image_source_eq_target, hd', ← range_domRestrict]; rfl
  refine ⟨_, inferInstance, c, e, down, ?_, ?_⟩
  · intro i j ne
    rw [targ, targ]
    by_contra h
    exact ne (Subtype.ext (by rw [← hx, ← hx]; exact range_eq hr hp hu _ _ h))
  · rw [← ru]
    refine Subset.antisymm (fun b hb => ?_) (iUnion_subset fun j => ?_)
    · obtain ⟨y, hy⟩ := total hr hp b hb
      apply mem_iUnion.mpr
      exact ⟨⟨_,mem_range_self y⟩, by rw [targ']; exact hy⟩
    · rw [targ]
      rintro _ ⟨z,rfl⟩
      exact ⟨_, (congrFun (x j).prop z).symm⟩

private lemma mem_target {c : Tile T} (h : c.source = rond) : c.target ∈ tail c :=
  mem_map.mpr (mem_of_superset (show c.source ∈ _ from h.symm ▸ rond_mem) (fun _ hz => c.map_source hz))

lemma strip {d : Tile S} (hd : d.source = rond) {c : Tile T} {e} (h : Over p d c e) :
    tail c = comap p (tail d) ⊓ 𝓟 c.target := by
  have cd : c.source ∈ 𝓝[≠] 0 := h.dom.symm ▸ rond_mem
  refine le_antisymm (le_inf ?_ (le_principal_iff.mpr (mem_target h.dom))) ?_
  · rw [tail, ← tendsto_iff_comap, tendsto_map'_iff]
    let f (z : ℂ) := z ^ (e : ℕ)
    have ff : Tendsto f (𝓝[≠] 0) (𝓝[≠] 0) := by
      have t : Tendsto f (𝓝 0) (𝓝 0) := by
        simpa [e.pos.ne'] using (tendsto_id (α := ℂ) (x := 𝓝 0)).pow (e : ℕ)
      refine tendsto_nhdsWithin_iff.mpr ⟨t.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact pow_ne_zero _ hz
    refine (show Tendsto d (𝓝[≠] 0) (tail d) from le_rfl).comp ff |>.congr' ?_
    exact (eventually_mem_set.mpr cd).mono fun z hz => (h.eqn z hz).symm
  · intro v hv
    obtain ⟨r,hr,sub⟩ := Metric.mem_nhdsWithin_iff.mp (mem_map.mp hv)
    have b : d.source ∩ Metric.ball 0 (r ^ (e : ℕ)) ∈ 𝓝[≠] 0 :=
      inter_mem (hd.symm ▸ rond_mem) (mem_nhdsWithin_of_mem_nhds
        (Metric.ball_mem_nhds _ (pow_pos hr _)))
    refine mem_inf_principal.mpr ⟨_, image_mem_map b, ?_⟩
    rintro y ⟨z,⟨hz,hzr⟩,eq⟩ hy
    obtain ⟨w, hw, rfl⟩ := c.surjOn hy
    obtain rfl : z = _ := d.injOn hz (h.map w hw) (eq.trans (h.eqn w hw))
    rw [Metric.mem_ball, dist_zero_right, norm_pow,
      pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le e.pos.ne'] at hzr
    exact sub ⟨by simpa [Metric.mem_ball] using hzr, (h.dom ▸ hw : w ∈ rond).2⟩

lemma cape [IsSurface S] [IsSurface T]
    (hp : IsCoveringMap p) (hf : ∀ a, (p ⁻¹' {a}).Finite) (hol : Hol p)
    (c : Cap S) : Nonempty (Cap T) := by
  obtain ⟨I, _, d, ends, dom⟩ := CoverCompactification.ends c
  choose J fin t e up dis total using fun i => sheets hp hf hol (d i) (dom i)
  have eqn (i j) := strip (dom i) (up i j)
  refine CoverCompactification.cap (p := fun k : Sigma J => t k.1 k.2) ⟨?_, ?_, ?_⟩
  · exact fun ⟨i,j⟩ => (up i j).dom.symm ▸ rond_mem
  · rintro ⟨i,j⟩ ⟨i',j'⟩ ne
    change Disjoint (tail (t i j)) (tail (t i' j'))
    rw [eqn, eqn]
    by_cases h : i = i'
    · subst i'
      exact (disjoint_principal_principal.mpr (dis i (fun e => ne (by rw [e])))).mono
        inf_le_right inf_le_right
    · exact (disjoint_comap (ends.disjoint h)).mono inf_le_left inf_le_left
  · have escape_eq : cocompact T = comap p (cocompact S) :=
      le_antisymm (tendsto_iff_comap.mp (escape (DeckQuotients.proper hp hf)))
        (comap_cocompact_le hp.continuous)
    rw [escape_eq, ← ends.total, comap_iSup, iSup_sigma]
    apply iSup_congr
    intro i
    simp only [eqn]
    refine le_antisymm (iSup_le fun _ => inf_le_left) ?_
    intro v hv
    simp only [mem_iSup, mem_inf_principal] at hv
    have m := preimage_mem_comap (m := p) (mem_target (dom i))
    rw [total] at m
    filter_upwards [iInter_mem.mpr hv, m] with y hy hy'
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy'
    exact mem_iInter.mp hy j hj

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.EndsOfCover

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Set Function Topology

namespace CoverEndExtension

variable {U S : Type} [TopologicalSpace U] [ChartedSpace ℂ U]
  [TopologicalSpace S] [ChartedSpace ℂ S] {p : U → S}

lemma q_iff (hp : Reg p) (r : Roof p) (x y : U) :
    r.q x = r.q y ↔ ∃ γ ∈ r.ψ.ker, γ.val x = y :=
  hp.fiber r.b_reg r.ψ (funext r.comm) r.q_equiv x y

variable [IsSurface S]

lemma kernel_roof (hp : Reg p) (hol : Hol p) (c : Nonempty (Cap S))
    (N : Subgroup (deck p)) (hn : N.Normal) (hf : N.FiniteIndex) :
    ∃ r : Roof p, r.ψ.ker = N := by
  obtain ⟨T, _, q, b, ψ, rq, rb, e, act, surj, rfl⟩ := hp.intermediate N
  have := Finite.of_equiv _ (QuotientGroup.quotientKerEquivOfSurjective ψ surj).toEquiv
  have := rb.connected
  obtain ⟨_, _, hb⟩ := QuotientCharts.surface_cover_reg rb
  obtain ⟨a⟩ := EndsOfCover.cape rb.cover rb.fibers_finite hb c.some
  have hq := FiniteSurfaceMaps.hol_cancel hb rb.cover.isLocalHomeomorph rq.cover.continuous (e.symm ▸ hol)
  exact ⟨⟨T, q, b, hq, rq, hb, rb, rb.fibers_finite, congrFun e, a, ψ, act, surj⟩, rfl⟩

lemma small_roof (hp : Reg p) (hol : Hol p) (c : Nonempty (Cap S))
    (N : Subgroup (deck p)) (hf : N.FiniteIndex) :
    ∃ r : Roof p, r.ψ.ker ≤ N := by
  obtain ⟨r,h⟩ := kernel_roof hp hol c N.normalCore inferInstance inferInstance
  exact ⟨r,h.symm ▸ N.normalCore_le⟩

lemma factor (hp : Reg p) (r s : Roof p) (le : r.ψ.ker ≤ s.ψ.ker) :
    ∃ f : r.T → s.T, FiniteHol f ∧ Reg f ∧ (∀ x, f (r.q x) = s.q x) ∧
      (∀ y, s.b (f y) = r.b y) := by
  have fac : FactorsThrough s.q r.q := by
    intro x y eq
    obtain ⟨γ,h,g⟩ := (q_iff hp r x y).mp eq
    exact (q_iff hp s x y).mpr ⟨γ,le h,g⟩
  have o : IsOpenQuotientMap r.q :=
    ⟨r.q_reg.surj, r.q_reg.cover.continuous, r.q_reg.cover.isOpenMap⟩
  obtain ⟨f,c,g⟩ := Reg.desc_map o s.q_reg.cover.continuous fac
  have e (y) : s.b (f y) = r.b y := by
    obtain ⟨x,rfl⟩ := r.q_reg.surj y
    rw [g, s.comm, r.comm]
  have : PathConnectedSpace s.T := QuotientCharts.pathConnectedSpace
  have reg := r.b_reg.between s.b_reg.cover c (funext e)
  have fin (z) : (f ⁻¹' {z}).Finite :=
    (r.b_finite (s.b z)).subset fun y h => (e y).symm.trans (congrArg _ h)
  refine ⟨f, ⟨?_, DeckQuotients.proper reg.cover fin, fin⟩, reg, g, e⟩
  apply FiniteSurfaceMaps.hol_cancel s.b_hol s.b_reg.cover.isLocalHomeomorph c
  rw [show s.b ∘ f = r.b from funext e]
  exact r.b_hol

lemma action (c : Cap S) (D : Subgroup (S ≃ₜ S)) (hol : ∀ γ : D, Hol γ.val) :
    ∃ α : D →* (c.X ≃ₜ c.X), (∀ γ, Hol (α γ)) ∧
      (∀ γ y, α γ (c.ι y) = c.ι (γ.val y)) := by
  choose a h using fun γ =>
    (CoverCompactification.prolong (hol γ) γ.val.isProperMap c c).exists
  have cont γ := (h γ).hol.continuous
  have one : a 1 = id := c.dense.equalizer (cont _) continuous_id (funext (h _).comm)
  have mul (g k) : a (g * k) = a g ∘ a k := by
    apply c.dense.equalizer (cont _) ((cont g).comp (cont k))
    funext x
    simp only [comp_apply, (h _).comm]
    rfl
  let : MulAction D c.X :=
    { smul := a
      one_smul := congrFun one
      mul_smul := fun g k => congrFun (mul g k) }
  have : ContinuousConstSMul D c.X := ⟨cont⟩
  exact ⟨{ toFun := Homeomorph.smul
           map_one' := DFunLike.coe_injective one
           map_mul' := fun g k => DFunLike.coe_injective (mul g k) },
    fun γ => (h γ).hol, fun γ => (h γ).comm⟩

lemma bar (r : Roof p) :
    ∃ α : deck r.b →* (r.cap.X ≃ₜ r.cap.X), (∀ γ, Hol (α γ)) ∧
      (∀ γ y, α γ (r.cap.ι y) = r.cap.ι (γ.val y)) :=
  action r.cap _ (FiniteSurfaceMaps.hol_cover r.b_hol r.b_reg.cover)

end CoverEndExtension

theorem Hoist.of_prerequisites : Hoist :=
  { surface_cover := QuotientCharts.surface_cover
    surface_cover_reg := QuotientCharts.surface_cover_reg
    universal := QuotientCharts.universal
    cap_dense := Cap.dense
    cap_conn := Cap.conn
    cap_id := ⟨Cap.refl _⟩
    cap_cover := fun hol hp hf c => EndsOfCover.cape hp hf hol c.some
    prolong := CoverCompactification.prolong
    prolong_finite := fun hb h => h.finiteHol hb
    prolong_degree := fun hb h => h.degree hb
    kernel_roof := CoverEndExtension.kernel_roof
    small_roof := CoverEndExtension.small_roof
    q_iff := CoverEndExtension.q_iff
    factor := CoverEndExtension.factor
    bar := CoverEndExtension.bar }

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
