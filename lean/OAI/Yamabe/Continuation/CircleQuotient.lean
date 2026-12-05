module

public import OAI.Yamabe.Manifolds.Lie.Structure
import OAI.Yamabe.Manifolds.Lie.Exponential
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.LocallyConvex.HahnBanach

namespace OAI

/-!
# Quotient by a central circle

Given an embedding of a circle group in the center of a Banach Lie group,
we construct the quotient Lie group and split off the circle on Lie algebras.
We use logarithms to write a local section explicitly.
-/

noncomputable section

namespace Yamabe.Continuation.PerturbedEquations.CentralQuotient

open Filter Topology

/-! ## Descending a germ -/

private theorem germ_desc {X Y E : Type*} [TopologicalSpace X]
    (f : X → E) (q : X → Y) (x : X)
    (h : ∀ᶠ p in 𝓝 (x, x), q p.1 = q p.2 → f p.1 = f p.2) :
    ∃ F : Y → E, ∀ᶠ z in 𝓝 x, F (q z) = f z := by
  classical
  let : Nonempty X := ⟨x⟩
  rw [nhds_prod_eq] at h
  obtain ⟨s, hs, t, ht, hst⟩ := mem_prod_iff.mp h
  refine ⟨fun y => f (Classical.epsilon fun z => z ∈ s ∧ q z = y), ?_⟩
  filter_upwards [hs, ht] with z zs zt
  obtain ⟨mem, eq⟩ := Classical.epsilon_spec (show ∃ w, w ∈ s ∧ q w = q z from ⟨z, zs, rfl⟩)
  exact @hst (_, _) ⟨mem, zt⟩ eq

private theorem quotient_germ
    {K G H E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace K] [One K] [Group H]
    (c : K → G) (hc : IsEmbedding c) (hc1 : c 1 = 1)
    (q : G →* H) (ker : ∀ g, q g = 1 → g ∈ Set.range c)
    (f : G → E) (hinv : ∀ᶠ p in 𝓝 ((1 : G), (1 : K)), f (p.1 * c p.2) = f p.1) :
    ∃ F : H → E, ∀ᶠ g in 𝓝 1, F (q g) = f g := by
  apply germ_desc
  rw [nhds_prod_eq] at hinv
  obtain ⟨s, hs, t, ht, h⟩ := mem_prod_iff.mp hinv
  rw [hc.nhds_eq_comap, hc1] at ht
  obtain ⟨v, hv, hvt⟩ := ht
  have tend : Tendsto (fun p : G × G => p.1⁻¹ * p.2) (𝓝 (1, 1)) (𝓝 1) := by
    simpa using! ((continuous_fst.inv.mul continuous_snd).continuousAt (x := ((1 : G), 1))).tendsto
  filter_upwards [continuous_fst.continuousAt hs, tend hv] with ⟨g, g'⟩ hs' hv' eq
  change q g = q g' at eq
  obtain ⟨k, hk⟩ := ker (g⁻¹ * g') (by rw [map_mul, map_inv, eq, inv_mul_cancel])
  have kt := hvt (show c k ∈ v from hk.symm ▸ hv')
  have : f (g * c k) = f g := @h (g, k) ⟨hs', kt⟩
  rw [hk, mul_inv_cancel_left] at this
  exact this.symm

/-! ## Smooth structure via local sections -/

open Yamabe.Manifolds
open scoped Yamabe.NormedInstances

section

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [Space X]

structure Sections (q : X → Y) where
  cont : Continuous q
  s : Y → Y → X
  event (y : Y) : ∀ᶠ z in 𝓝 y, q (s y z) = z ∧ ContinuousAt (s y) z ∧
    ∀ x, q x = z → SmoothAt ⊤ (s y ∘ q) x

namespace Sections

variable [Unparameterized X] {q : X → Y} (d : Sections q)

open Space

@[implicit_reducible]
def space : Space Y where
  ambient := ambient X
  embedding y z := embedding (d.s y y) (d.s y z)
  continuousAt_embedding y := (continuousAt_embedding _).comp (d.event y).self_of_nhds.2.1
  parameters := parameters X
  parameter y := parameter (d.s y y)
  continuous_parameter := continuous_iff_continuousAt.mpr fun y => by
    refine continuousAt_const (y := parameter (d.s y y)) |>.congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun _ => Unparameterized.leaf _ _

lemma plain : letI := d.space; Unparameterized Y := by
  let := d.space
  exact ⟨fun y z => Unparameterized.leaf (d.s y y) (d.s z z)⟩

private theorem fits_self {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Space X] [Space Y]
    {f : X → Y} {x} (h : SmoothAt ⊤ f x) : Fits ⊤ f Set.univ x := by
  have := h.test
  rw [Set.insert_eq_of_mem (Set.mem_univ _), nhdsWithin_univ] at this
  exact this.self_of_nhds

lemma smooth_q : letI := d.space; Smooth ⊤ q := by
  let := d.space
  refine fun _ => ⟨?_⟩
  rw [Set.insert_eq_of_mem (Set.mem_univ _)]
  refine Eventually.of_forall fun x => ?_
  have H := fits_self ((d.event (q x)).self_of_nhds.2.2 x rfl)
  refine ⟨d.cont.continuousWithinAt, ?_, H.chart⟩
  exact ⟨id, Eventually.of_forall fun _ => continuousAt_id, Eventually.of_forall fun z =>
    Unparameterized.leaf z (d.s (q z) (q z))⟩

lemma smoothAt_s (y : Y) : letI := d.space; SmoothAt ⊤ (d.s y) y := by
  let := d.space
  refine ⟨?_⟩
  rw [Set.insert_eq_of_mem (Set.mem_univ _), nhdsWithin_univ]
  filter_upwards [d.event y] with z hz
  refine ⟨hz.2.1.continuousWithinAt, ?_, ?_⟩
  · exact ⟨id, Eventually.of_forall fun _ => continuousAt_id, Eventually.of_forall fun w =>
      Unparameterized.leaf (d.s w w) (d.s y w)⟩
  · intro k hk
    have he := (d.event z).self_of_nhds
    obtain ⟨g, hg, hg'⟩ := (fits_self (hz.2.2 (d.s z z) he.1)).chart k hk
    rw [nhdsWithin_univ] at hg'
    refine ⟨g, hg, ?_⟩
    rw [nhdsWithin_univ]
    filter_upwards [d.event z, he.2.1.eventually hg'] with w hw heq
    change g (parameter (d.s w w)) (embedding (d.s z z) (d.s z w)) = _
    rw [show parameter (d.s w w) = parameter (d.s z w) from Unparameterized.leaf _ _, heq]
    rw [Function.comp_apply, Function.comp_apply, he.1, hw.1]

end Sections
end

section smooth

variable {G H : Type}
    [Group G] [TopologicalSpace G] [Space G] [SmoothGroup G]
    [Group H] [TopologicalSpace H]

omit [TopologicalSpace H] in
private theorem smoothAt_pull_eq {Y : Type} [TopologicalSpace Y] [Space Y]
    {q : G →* H} {f : H → Y} {x y} (hf : SmoothAt ⊤ (f ∘ q) x)
    (h : q y = q x) : SmoothAt ⊤ (f ∘ q) y := by
  let k := x * y⁻¹
  have hk : q k = 1 := by simp only [k, map_mul, map_inv, h, mul_inv_cancel]
  have he : k * y = x := by simp only [k, mul_assoc, inv_mul_cancel, mul_one]
  have ha : SmoothAt ⊤ (fun z => k * z) y := smoothAt_const.gmul smoothAt_id
  rw [← he] at hf
  have eq : (f ∘ q) ∘ (fun z => k * z) = f ∘ q := by
    funext z
    simp only [Function.comp_apply, map_mul, hk, one_mul]
  rw [← eq]
  exact hf.comp ha

private theorem smooth_descent
    [Unparameterized G] [IsTopologicalGroup H]
    (q : G →* H) (cont : Continuous q) (op : IsOpenMap q) (surj : Function.Surjective q)
    (s : H → G) (hs : SmoothAt ⊤ (s ∘ q) 1) (eq : ∀ᶠ y in 𝓝 1, q (s y) = y) :
    ∃ _ : Space H, Unparameterized H ∧ Smooth ⊤ q ∧
      ∀ h, ∃ t, SmoothAt ⊤ t h ∧ ∀ᶠ y in 𝓝 h, q (t y) = y := by
  suffices h : Nonempty (Sections q) by
    obtain ⟨d⟩ := h
    exact ⟨d.space, d.plain, d.smooth_q, fun h => ⟨d.s h, d.smoothAt_s h, (d.event h).mono fun _ hy => hy.1⟩⟩
  choose r hr using surj
  refine ⟨⟨cont, fun h y => r h * s (h⁻¹ * y), ?_⟩⟩
  intro h
  set t : H → G := fun y => r h * s (h⁻¹ * y)
  have eq' : ∀ᶠ y in 𝓝 h, q (t y) = y := by
    have tend : Tendsto (fun y => h⁻¹ * y) (𝓝 h) (𝓝 1) := by
      simpa using! (((continuous_const (y := h⁻¹)).mul continuous_id).tendsto h)
    filter_upwards [tend.eventually eq] with y hy
    rw [show t y = _ from rfl, map_mul, hr, hy, mul_inv_cancel_left]
  have ht : SmoothAt ⊤ (t ∘ q) (r h) := by
    have et : t ∘ q = fun g => r h * (s ∘ q) ((r h)⁻¹ * g) := by
      funext g
      rw [Function.comp_apply, Function.comp_apply, map_mul, map_inv, hr]
    rw [et]
    rw [← inv_mul_cancel (r h)] at hs
    exact smoothAt_const.gmul (hs.comp (smoothAt_const.gmul smoothAt_id))
  have nhds_eq : ∀ g : G, map q (𝓝 g) = 𝓝 (q g) := fun _ => op.map_nhds_eq cont.continuousAt
  rw [← show map q (𝓝 (r h)) = 𝓝 h by rw [nhds_eq, hr]] at eq' ⊢
  rw [eventually_map] at eq' ⊢
  filter_upwards [eq', ht.eventually] with g hg ha
  refine ⟨hg, ?_, fun x hx => smoothAt_pull_eq ha hx⟩
  rw [ContinuousAt, ← nhds_eq, tendsto_map'_iff]
  exact ha.continuousAt

private theorem smoothGroup_descent [Space H]
    (q : G →* H) (hq : Smooth ⊤ q)
    (lift : ∀ h, ∃ t, SmoothAt ⊤ t h ∧ ∀ᶠ y in 𝓝 h, q (t y) = y) :
    SmoothGroup H := by
  constructor
  · rintro ⟨x, y⟩
    obtain ⟨s, hs, es⟩ := lift x
    obtain ⟨t, ht, et⟩ := lift y
    have ha : SmoothAt ⊤ (fun p : H × H => q (s p.1 * t p.2)) (x, y) :=
      (hq _).comp ((hs.comp (smoothAt_fst (p := (x, y)))).gmul
        (ht.comp (smoothAt_snd (p := (x, y)))))
    apply ha.congr_of_eventuallyEq
    have ef : Tendsto Prod.fst (𝓝 (x, y)) (𝓝 x) := continuousAt_fst
    have eg : Tendsto Prod.snd (𝓝 (x, y)) (𝓝 y) := continuousAt_snd
    filter_upwards [ef.eventually es, eg.eventually et] with z hx hy
    rw [map_mul, hx, hy]
  · intro x
    obtain ⟨s, hs, es⟩ := lift x
    have ha : SmoothAt ⊤ (fun y => q (s y)⁻¹) x := (hq _).comp hs.ginv
    apply ha.congr_of_eventuallyEq
    filter_upwards [es] with y hy
    rw [map_inv, hy]

end smooth

variable {K G : Type}
  [Group K] [TopologicalSpace K] [Space K] [LieGroup K]
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]

public structure CircleQuotient (c : K →G G) where
  H : Type
  [grp : Group H]
  [top : TopologicalSpace H]
  [space : Space H]
  [lg : LieGroup H]
  q : G →G H
  openMap : IsOpenMap q
  ker (g : G) : q g = 1 ↔ g ∈ Set.range c
  lift (h : H) : ∃ s, SmoothAt ⊤ s h ∧ ∀ᶠ x in 𝓝 h, q (s x) = x
  ι : Lie H →L[ℝ] Lie G
  exp (x : Lie H) : q (Lie.exp G (ι x)) = Lie.exp H x
  π : Lie G →L[ℝ] Lie H
  split (x) : π (ι x) = x
  rank : Module.finrank ℝ π.ker = 1

attribute [instance] CircleQuotient.grp CircleQuotient.top CircleQuotient.space CircleQuotient.lg

omit [LieGroup K] in
public theorem CircleQuotient.surjective {c : K →G G} (d : CircleQuotient c) :
    Function.Surjective d.q := by
  intro h
  obtain ⟨s, _, hs⟩ := d.lift h
  exact ⟨s h, hs.self_of_nhds⟩

section build

omit [LieGroup K] in
private theorem build
    (c : K →G G)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (i : E →L[ℝ] Lie G) (p : Lie G →L[ℝ] E) (split : ∀ x, p (i x) = x)
    (rank : Module.finrank ℝ p.ker = 1)
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (q : G →* H) (cont : Continuous q) (op : IsOpenMap q) (surj : Function.Surjective q)
    (ker : ∀ g, q g = 1 ↔ g ∈ Set.range c)
    (exp_p : ∀ x, q (Lie.exp G (i (p x))) = q (Lie.exp G x))
    (log : H → E) (log_eq : ∀ᶠ g in 𝓝 1, log (q g) = p (Lie.log G g)) :
    Nonempty (CircleQuotient c) := by
  let s : H → G := fun h => Lie.exp G (i (log h))
  have hlogq : SmoothAt ⊤ (log ∘ q) 1 :=
    ((smooth_iff.mpr p.contDiff _).comp (Lie.smoothAt_log G)).congr_of_eventuallyEq log_eq
  have hs : SmoothAt ⊤ (s ∘ q) 1 :=
    (Lie.smooth_exp G _).comp ((smooth_iff.mpr i.contDiff _).comp hlogq)
  have eq : ∀ᶠ h in 𝓝 1, q (s h) = h := by
    rw [← map_one q, ← op.map_nhds_eq cont.continuousAt, eventually_map]
    filter_upwards [log_eq, Lie.exp_log_ee G] with g hg hg'
    rw [show s (q g) = Lie.exp G (i (log (q g))) from rfl, hg, exp_p, hg']
  obtain ⟨space, plain, hq, lift⟩ := smooth_descent q cont op surj s hs eq
  let d : LieData H := {
    toSmoothGroup := smoothGroup_descent q hq lift
    toUnparameterized := plain
    Lie := E
    exp := fun x => q (Lie.exp G (i x))
    log := log
    smooth_exp := hq.comp ((Lie.smooth_exp G).comp (smooth_iff.mpr i.contDiff))
    smoothAt_log := by
      obtain ⟨t, ht, et⟩ := lift 1
      have ht1 : q (t 1) = q 1 := et.self_of_nhds.trans (map_one q).symm
      apply ((smoothAt_pull_eq hlogq ht1).comp ht).congr_of_eventuallyEq
      filter_upwards [et] with h eh using congrArg log eh.symm
    log_exp_eventually := by
      have hi : Tendsto i (𝓝 0) (𝓝 0) := by
        simpa only [map_zero] using (i.continuous.tendsto 0)
      have he : Tendsto (Lie.exp G) (𝓝 0) (𝓝 1) := by
        simpa only [Lie.exp_zero] using (Lie.smooth_exp G 0).continuousAt.tendsto
      filter_upwards [hi.eventually (he.eventually log_eq),
        hi.eventually (Lie.log_exp_ee G)] with x hx hx'
      rw [hx, hx', split]
    exp_log_eventually := eq
    exp_add_smul := fun a b x => by rw [map_smul, map_smul, map_smul,
      Lie.exp_add_smul, map_mul]
  }
  let := LieGroup.of d
  exact ⟨{
    H := H
    q := ⟨q, hq⟩
    openMap := op
    ker := ker
    lift := lift
    ι := i
    exp := fun _ => rfl
    π := p
    split := split
    rank := rank
  }⟩

end build

private theorem exp_add_c (c : K →G G) (hc : ∀ z g, c z * g = g * c z)
    (x : Lie G) (y : Lie K) :
    Lie.exp G (x + c.dLie y) = Lie.exp G x * c (Lie.exp K y) := by
  rw [c.map_exp, Lie.exp_add_of_commute]
  intro t
  rw [← map_smul, ← c.map_exp]
  exact (hc _ _).symm

private theorem log_mul_c (c : K →G G) (hc : ∀ z g, c z * g = g * c z) :
    ∀ᶠ z in 𝓝 ((1 : G), (1 : K)),
      Lie.log G (z.1 * c z.2) = Lie.log G z.1 + c.dLie (Lie.log K z.2) := by
  have tend :
      Tendsto (fun z => Lie.log G z.1 + c.dLie (Lie.log K z.2)) (𝓝 (1, 1)) (𝓝 0) := by
    have h : ContinuousAt (fun z : G × K => Lie.log G z.1 + c.dLie (Lie.log K z.2)) (1, 1) :=
      ((Lie.smoothAt_log G).continuousAt.comp (x := (1,1)) (f := Prod.fst) continuousAt_fst).add
        (c.dLie.continuous.continuousAt.comp ((Lie.smoothAt_log K).continuousAt.comp (x := (1,1)) (f := Prod.snd) continuousAt_snd))
    simpa only [Lie.log_one, map_zero, add_zero] using h.tendsto
  filter_upwards [tend.eventually (Lie.log_exp_ee G),
    continuousAt_fst.eventually (Lie.exp_log_ee G),
    continuousAt_snd.eventually (Lie.exp_log_ee K)] with z h h₁ h₂
  rw [exp_add_c c hc, h₁, h₂] at h
  exact h

open scoped LieCharts in
public theorem quotient [CompactSpace K] (c : K →G G) (hi : Function.Injective c)
    (hc : ∀ z g, c z * g = g * c z) (hrk : Module.finrank ℝ (Lie K) = 1) :
    Nonempty (CircleQuotient c) := by
  let N := c.toMonoidHom.range
  have : N.Normal := by
    constructor
    rintro _ ⟨z, rfl⟩ g
    change g * c z * g⁻¹ ∈ N
    rw [← hc, mul_inv_cancel_right]
    exact ⟨z, rfl⟩
  let q := QuotientGroup.mk' N
  have ker : ∀ g, q g = 1 ↔ g ∈ Set.range c := fun g => QuotientGroup.eq_one_iff _
  let R := c.dLie.range
  have rank : Module.finrank ℝ R = 1 :=
    (LinearMap.finrank_range_of_inj (f := c.dLie.toLinearMap)
      (c.injective_dLie hi)).trans hrk
  have : FiniteDimensional ℝ R := .of_finrank_pos (rank.symm ▸ zero_lt_one)
  obtain ⟨E, h⟩ := (Submodule.ClosedComplemented.of_finiteDimensional R).exists_isTopCompl
  have : CompleteSpace E := h.isClosed'.completeSpace_coe
  let i := E.subtypeL
  let p := E.projectionOntoL R h.symm
  have sp : ∀ x, p (i x) = x := Submodule.projectionOntoL_apply_left h.symm
  have kp : p.ker = R := Submodule.ker_projectionOntoL h.symm
  have z : ∀ x, p x = 0 ↔ x ∈ R := fun x => by rw [← kp]; rfl
  have hp : ∀ x, q (Lie.exp G (i (p x))) = q (Lie.exp G x) := by
    intro x
    have : i (p x) - x ∈ R := (z _).mp (by rw [map_sub, sp, sub_self])
    obtain ⟨y, hy⟩ := this
    change c.dLie y = _ at hy
    rw [show i (p x) = x + c.dLie y by rw [hy, add_sub_cancel],
      exp_add_c c hc, map_mul, (ker _).mpr ⟨_, rfl⟩, mul_one]
  have emb := (c.smooth.continuous.isClosedEmbedding hi).isEmbedding
  have hinv : ∀ᶠ u in 𝓝 ((1 : G), (1 : K)),
      p (Lie.log G (u.1 * c u.2)) = p (Lie.log G u.1) := by
    filter_upwards [log_mul_c c hc] with u hu
    rw [hu, map_add, (z (c.dLie (Lie.log K u.2))).mpr ⟨_, rfl⟩, add_zero]
  obtain ⟨log, hl⟩ := quotient_germ c emb (map_one c) q (fun g => (ker g).mp)
    (fun g => p (Lie.log G g)) hinv
  exact build c i p sp (kp.symm ▸ rank) q QuotientGroup.continuous_mk
    QuotientGroup.isOpenMap_coe QuotientGroup.mk_surjective ker hp log hl

end Yamabe.Continuation.PerturbedEquations.CentralQuotient

end

end OAI
