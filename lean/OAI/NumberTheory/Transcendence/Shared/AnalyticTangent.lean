module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Order.Filter.FilterProduct
import OAI.NumberTheory.Transcendence.Shared.FieldJet
import OAI.NumberTheory.Transcendence.Geo.An.Weierstrass
import OAI.NumberTheory.Transcendence.Geo.An.Hadamard

/-!
# Relative critical values of analytic germs

Given a finite-dimensional analytic system `f = 0` and another analytic scalar
`g`, a nearby zero at which the Zariski tangent is killed by `dg` has g-value
equal to the central one. (Over ℂ here.)

Apply Noether normalization to the ideal of an ultraproduct point, keeping the
last coordinate `t = g` in the base. We lift d/dt to a derivation of the
ultrapower field satisfying analytic chain rules. Over a finite projection by a
distinguished equation, differentiate the forgotten coordinate just as a field
element. Division by **the square** of the equation shows that any observable
(including the equation itself), with its jet, can be replaced by a polynomial,
so the chain rule holds for this lift.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.AnalyticTangent

open Function Filter Topology TrivSqZeroExt
open scoped DualNumber

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {ι : Type*} {p v : ι → E} {U : Ultrafilter ι} {f g : E → ℂ}

abbrev K (U : Ultrafilter ι) := Germ U.toFilter ℂ

def jet (U : Ultrafilter ι) (p v : ι → E) (f : E → ℂ) : (K U)[ε] :=
  (↑(f ∘ p), ↑(fun i => fderiv ℂ f (p i) (v i)))

theorem fst_zero_iff :
    (jet U p v f).fst = 0 ↔ ∀ᶠ i in U, f (p i) = 0 :=
  Germ.coe_eq (f := f ∘ p) (g := fun _ => 0)

theorem jet_zero : jet U p v 0 = 0 := by
  refine TrivSqZeroExt.ext rfl (Germ.coe_eq.mpr ?_)
  exact Eventually.of_forall fun i => by simp

theorem jet_one : jet U p v 1 = 1 := by
  refine TrivSqZeroExt.ext rfl (Germ.coe_eq.mpr ?_)
  exact Eventually.of_forall fun i => by simp

theorem jet_neg : jet U p v (-f) = -jet U p v f := by
  refine TrivSqZeroExt.ext rfl (Germ.coe_eq.mpr ?_)
  exact Eventually.of_forall fun i => by simp [fderiv_neg]

section tends
variable (hp : Tendsto p U (𝓝 0))
include hp

theorem jet_add (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jet U p v (f + g) = jet U p v f + jet U p v g := by
  refine TrivSqZeroExt.ext rfl (Germ.coe_eq.mpr ?_)
  filter_upwards [hp.eventually hf.eventually_analyticAt,
    hp.eventually hg.eventually_analyticAt] with i hi hj
  rw [fderiv_add hi.differentiableAt hj.differentiableAt]
  rfl

theorem jet_mul (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jet U p v (f * g) = jet U p v f * jet U p v g := by
  refine TrivSqZeroExt.ext rfl (Germ.coe_eq.mpr ?_)
  filter_upwards [hp.eventually hf.eventually_analyticAt,
    hp.eventually hg.eventually_analyticAt] with i hi hj
  rw [fderiv_mul hi.differentiableAt hj.differentiableAt]
  simp [mul_comm]

theorem jet_congr (he : f =ᶠ[𝓝 0] g) : jet U p v f = jet U p v g := by
  refine TrivSqZeroExt.ext (Germ.coe_eq.mpr (hp.eventually he)) (Germ.coe_eq.mpr ?_)
  filter_upwards [hp.eventually (he.fderiv (𝕜 := ℂ))] with _ hi
  rw [hi]

theorem jet_comp (A : E →L[ℂ] F) {f : F → ℂ} (hf : AnalyticAt ℂ f 0) :
    jet U p v (f ∘ A) = jet U (A ∘ p) (A ∘ v) f := by
  have t : Tendsto (A ∘ p) U (𝓝 0) := map_zero A ▸ A.continuous.continuousAt.tendsto.comp hp
  refine TrivSqZeroExt.ext rfl (Germ.coe_eq.mpr ?_)
  filter_upwards [t.eventually hf.eventually_analyticAt] with i hi
  rw [comp_apply] at hi
  rw [fderiv_comp _ hi.differentiableAt A.differentiableAt, A.fderiv]
  rfl

def jets (hp : Tendsto p U (𝓝 0)) (v : ι → E) : Subring (K U)[ε] where
  carrier := {b | ∃ f, AnalyticAt ℂ f 0 ∧ jet U p v f = b}
  zero_mem' := ⟨_, analyticAt_const, jet_zero⟩
  one_mem' := ⟨_, analyticAt_const, jet_one⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨_, hf.neg, jet_neg⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨_, hf.add hg, jet_add hp hf hg⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨_, hf.mul hg, jet_mul hp hf hg⟩

def rules (hp : Tendsto p U (𝓝 0)) (v : ι → E) (S : Subring (K U)[ε]) : Subring (E → ℂ) where
  carrier := {f | AnalyticAt ℂ f 0 ∧ jet U p v f ∈ S}
  zero_mem' := ⟨analyticAt_const, by rw [jet_zero]; exact S.zero_mem⟩
  one_mem' := ⟨analyticAt_const, by rw [jet_one]; exact S.one_mem⟩
  neg_mem' h := ⟨h.1.neg, by rw [jet_neg]; exact S.neg_mem h.2⟩
  add_mem' h k := ⟨h.1.add k.1, by rw [(jet_add hp h.1 k.1)]; exact S.add_mem h.2 k.2⟩
  mul_mem' h k := ⟨h.1.mul k.1, by rw [jet_mul hp h.1 k.1]; exact S.mul_mem h.2 k.2⟩

end tends

def Good (U : Ultrafilter ι) (p v : ι → E) : Prop :=
  ∀ f, AnalyticAt ℂ f 0 → (jet U p v f).fst = 0 → jet U p v f = 0

theorem good_generic (hp : Tendsto p U (𝓝 0))
    (hg : ∀ f : E → ℂ, AnalyticAt ℂ f 0 → (∀ᶠ i in U, f (p i) = 0) → f =ᶠ[𝓝 0] 0) :
    Good U p v := by
  intro f hf hf0
  rw [jet_congr hp (hg f hf (fst_zero_iff.mp hf0)), jet_zero]

theorem Good.map (hp : Tendsto p U (𝓝 0)) (h : Good U p v) (A : E →L[ℂ] F) :
    Good U (A ∘ p) (A ∘ v) := by
  intro f hf
  rw [← jet_comp hp A hf]
  exact h _ ((show AnalyticAt ℂ f (A 0) by simpa).comp (A.analyticAt _))

theorem Good.lift [FiniteDimensional ℂ E]
    {p : ι → E × ℂ} (hp : Tendsto p U (𝓝 0)) (hv : Good U (Prod.fst ∘ p) v)
    {f : E × ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (h0 : ∀ᶠ i in U, f (p i) = 0)
    (hd : ¬ (fun z => f (0,z)) =ᶠ[𝓝 0] 0) :
    ∃ w, Prod.fst ∘ w = v ∧ Good U p w := by
  have : CharZero (K U) := ⟨fun n m h => Nat.cast_injective
    ((Germ.coe_eq (f := fun _ => (n : ℂ)) (g := fun _ => m)).mp h).exists.choose_spec⟩
  have hp₁ : Tendsto (Prod.fst ∘ p) U (𝓝 0) := continuous_fst.continuousAt.tendsto.comp hp
  obtain ⟨σ, hσ, hσ'⟩ := FieldJet.exists_section_of_subring (jets hp₁ v) (by
    rintro _ ⟨g, hg, rfl⟩
    exact hv g hg)
  let t : K U := ↑(Prod.snd ∘ p)
  obtain ⟨dt, hdt⟩ : ∃ dt : ι → ℂ, (dt : K U) = (σ t).snd :=
    Germ.inductionOn (σ t).snd (p := fun y => ∃ dt : ι → ℂ, ↑dt = y) fun _ => ⟨_, rfl⟩
  let w := fun i => (v i, dt i)
  refine ⟨w, rfl, fun g hg => ?_⟩
  suffices mem : jet U p w g ∈ σ.range by
    obtain ⟨x, hx⟩ := mem
    rw [← hx, hσ]
    rintro rfl
    rw [map_zero]
  let R := rules hp w σ.range
  have vertical : Prod.snd ∈ R := by
    refine ⟨analyticAt_snd, t, TrivSqZeroExt.ext (hσ t) ?_⟩
    rw [← hdt]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun i => by simp [fderiv_snd, w])
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℕ∞) = analyticOrderAt (fun z => (f * f) (0,z)) 0 :=
    ENat.ne_top_iff_exists.mp fun hh => hd ((analyticOrderAt_eq_top.mp hh).mono
      fun _ h => mul_self_eq_zero.mp h)
  obtain ⟨q, r, hq, hr, h⟩ := Analytic.weierstrass_division (x := 0)
    (f := f * f) (hf.mul hf) hg hn.symm
  have he : g =ᶠ[𝓝 0] f * f * q + ∑ i, r i ∘ Prod.fst * Prod.snd ^ i.val := by
    filter_upwards [h] with z hz
    simpa [Finset.sum_apply] using hz
  rw [jet_congr hp he]
  have hq' : f * f * q ∈ R := by
    refine ⟨(hf.mul hf).mul hq, ?_⟩
    have hz : jet U p w (f * f) = 0 := by
      rw [jet_mul hp hf hf]
      ext <;> simp [(fst_zero_iff (v := w) (f := f)).mpr h0, snd_mul]
    rw [jet_mul hp (f := f * f) (hf.mul hf) hq, hz, zero_mul]
    exact σ.range.zero_mem
  have hr' (i : Fin n) : r i ∘ Prod.fst ∈ R := by
    refine ⟨AnalyticAt.comp (f := Prod.fst) (hr i) analyticAt_fst, ?_⟩
    have je : jet U p w (r i ∘ Prod.fst) = jet U _ _ _ :=
      jet_comp hp (ContinuousLinearMap.fst ..) (hr i)
    rw [je]
    exact ⟨_, hσ' _ ⟨_, hr i, rfl⟩⟩
  exact (R.add_mem hq' (R.sum_mem (fun i _ => R.mul_mem (hr' i) (R.pow_mem vertical _)))).2

open Metric

theorem zero_on_line (hf : AnalyticAt ℂ f 0) :
    ∀ᶠ e : E in 𝓝 0, ((fun z : ℂ => f (z • e)) =ᶠ[𝓝 0] 0) → f e = 0 := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  filter_upwards [ball_mem_nhds (0 : E) hr] with e he h0
  have a : AnalyticOnNhd ℂ (fun z : ℂ => f (z • e)) (closedBall 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff] at he
    rw [mem_closedBall_zero_iff] at hz
    have s : z • e ∈ ball (0:E) r := by
      rw [mem_ball_zero_iff, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg e) hz).trans_lt he
    exact AnalyticAt.comp (f := fun z => z • e) (h s) (analyticAt_id.smul analyticAt_const)
  simpa using a.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_closedBall ..).isPreconnected (mem_closedBall_self zero_le_one) h0
      (show (1:ℂ) ∈ closedBall 0 1 by simp)

variable [FiniteDimensional ℂ E] {L : E →L[ℂ] ℂ}

open Analytic in
theorem factor (hf : AnalyticAt ℂ f 0) {d : E} (hd : L d = 1)
    (hl : ∀ e, L e = 0 → (fun z : ℂ => f (z • e)) =ᶠ[𝓝 0] 0) :
    ∃ g, AnalyticAt ℂ g 0 ∧ f =ᶠ[𝓝 0] fun x => L x * g x := by
  let D : E →L[ℂ] E := .id ℂ E - L.smulRight d
  have a := divDiff_analyticAt hf
  rw [show ((0:E),(0:E)) = (id 0, D 0) by simp] at a
  refine ⟨fun x => divDiff f x (D x) d, ((ContinuousLinearMap.apply ℂ ℂ d).analyticAt _).comp
    (a.comp₂ analyticAt_id (D.analyticAt _)), ?_⟩
  have t : Tendsto D (𝓝 0) (𝓝 0) := by simpa using D.continuous.tendsto 0
  filter_upwards [(tendsto_id.prodMk_nhds t).eventually (divDiff_eventually hf),
    t.eventually (zero_on_line hf)] with x hx hx'
  have z : f (D x) = 0 := hx' (hl _ (by simp [D, hd]))
  change divDiff f x (D x) (x - D x) = f x - f (D x) at hx
  rw [← smul_eq_mul, ← map_smul, show L x • d = x - D x by simp [D], hx, z, sub_zero]

theorem good_no_direction (hp : Tendsto p U (𝓝 0))
    (hne : ∀ᶠ i in U, L (p i) ≠ 0) {d : E} (hd : L d = 1)
    (hh : ∀ f : E → ℂ, AnalyticAt ℂ f 0 → (∀ᶠ i in U, f (p i) = 0) →
      ∀ e, L e = 0 → (fun z : ℂ => f (z • e)) =ᶠ[𝓝 0] 0) :
    Good U p v := by
  refine good_generic hp (fun f hf h0 => ?_)
  filter_upwards [zero_on_line hf] with e he
  refine he (analyticOrderAt_eq_top.mp ?_)
  suffices hall : ∀ n : ℕ, n ≤ analyticOrderAt (fun z : ℂ => f (z • e)) 0 by
    by_contra hn
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hn
    specialize hall (m+1)
    rw [← hm, Nat.cast_le] at hall
    omega
  let l := ContinuousLinearMap.toSpanSingleton ℂ e
  have t : Tendsto l (𝓝 0) (𝓝 0) := by simpa using l.continuous.tendsto 0
  have a : AnalyticAt ℂ (L ∘ l) 0 := (L.analyticAt _).comp (l.analyticAt _)
  clear he
  change ∀ n : ℕ, n ≤ analyticOrderAt (f ∘ l) 0
  intro n
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    obtain ⟨g, hg, heq⟩ := factor hf hd (hh f hf h0)
    have he : f ∘ l =ᶠ[𝓝 0] (L ∘ l) * (g ∘ l) := t.eventually heq
    have b : AnalyticAt ℂ (g ∘ l) 0 :=
      AnalyticAt.comp (by simpa) (l.analyticAt _)
    rw [analyticOrderAt_congr he, analyticOrderAt_mul a b, Nat.cast_succ, add_comm _ 1]
    refine add_le_add (Order.one_le_iff_ne_zero.mpr ?_) (ih _ hg ?_)
    · simp [Ne, analyticOrderAt_eq_zero, a]
    · filter_upwards [hne, h0, hp.eventually heq] with i hi hi' hi''
      exact (mul_eq_zero.mp (hi''.symm.trans hi')).resolve_left hi

open Module

theorem exists_good (hp : Tendsto p U (𝓝 0)) (hne : ∀ᶠ i in U, L (p i) ≠ 0) :
    ∃ v, Good U p v ∧ ∀ i, L (v i) = 1 := by
  induction n : finrank ℂ E using Nat.strong_induction_on generalizing E with
  | h n ih =>
    by_cases hh : ∀ f : E → ℂ, AnalyticAt ℂ f 0 → (∀ᶠ i in U, f (p i) = 0) →
      ∀ e, L e = 0 → (fun z : ℂ => f (z • e)) =ᶠ[𝓝 0] 0
    · obtain ⟨i, hi⟩ := hne.exists
      let d := (L (p i))⁻¹ • p i
      have hd : L d = 1 := by simp [d, hi]
      exact ⟨fun _ => d, good_no_direction hp hne hd hh, fun _ => hd⟩
    push Not at hh
    obtain ⟨f, hf, h0, e, he, hd⟩ := hh
    have en : e ≠ 0 := by
      rintro rfl
      have hz : f 0 = 0 := tendsto_nhds_unique_of_eventuallyEq
        (hf.continuousAt.tendsto.comp hp) tendsto_const_nhds h0
      exact hd (Eventually.of_forall fun _ => by simp [hz])
    obtain ⟨T, hT⟩ : ∃ T : E →L[ℂ] ℂ, T e = 1 := by
      obtain ⟨t, ht⟩ := Projective.exists_dual_eq_one ℂ en
      exact ⟨t.toContinuousLinearMap, ht⟩
    let H := LinearMap.ker T.toLinearMap
    have hr : finrank ℂ H < finrank ℂ E := Submodule.finrank_lt fun h => by
      have : e ∈ H := by rw [h]; trivial
      exact one_ne_zero (hT.symm.trans this)
    let D : E →L[ℂ] E := .id ℂ E - T.smulRight e
    let A := (D.codRestrict H (fun x => show T (D x) = 0 by simp [D, hT])).prod T
    let B := H.subtypeL.coprod (ContinuousLinearMap.toSpanSingleton ℂ e)
    let q := A ∘ p
    have hq : Tendsto q U (𝓝 0) := map_zero A ▸ A.continuous.continuousAt.tendsto.comp hp
    have hB (i) : B (q i) = p i := sub_add_cancel _ _
    let L' := L.comp H.subtypeL
    have hL (z) : L' z.1 = L (B z) := by
      simp [L', B, he]
    have hn : ∀ᶠ i in U, L' ((Prod.fst ∘ q) i) ≠ 0 := by
      simpa [hL, hB]
    have hq₁ : Tendsto (Prod.fst ∘ q) U (𝓝 0) := continuous_fst.continuousAt.tendsto.comp hq
    obtain ⟨v, hv, hv'⟩ := ih _ (hr.trans_eq ‹_›) hq₁ hn rfl
    obtain ⟨w, rfl, hw⟩ := hv.lift hq (f := f ∘ B)
      (AnalyticAt.comp (by simpa) (B.analyticAt _)) (by simpa [hB]) (by simpa [B])
    rw [← (show B ∘ q = p from funext hB)]
    exact ⟨_, hw.map hq B, fun i => (hL _).symm.trans (hv' i)⟩

variable [FiniteDimensional ℂ F]

theorem tangent_linear {f : E → F} (hf : AnalyticAt ℂ f 0) (L : E →L[ℂ] ℂ) :
    ∀ᶠ z in 𝓝 0, f z = 0 → L z ≠ 0 → ∃ v, fderiv ℂ f z v = 0 ∧ L v = 1 := by
  apply mem_iff_ultrafilter.mpr
  intro U hU
  suffices h : ∀ᶠ z in U, f z = 0 → L z ≠ 0 → ∃ v, fderiv ℂ f z v = 0 ∧ L v = 1 from h
  rcases U.em (fun z => f z = 0 ∧ L z ≠ 0) with h|h
  swap
  · exact h.mono fun z hz h₁ h₂ => (hz ⟨h₁,h₂⟩).elim
  obtain ⟨v, hv, hv'⟩ := exists_good (tendsto_id'.mpr hU) (L := L) (h.mono fun _ => And.right)
  have := FiniteDimensional.complete ℂ F
  have h₁ (s : F →L[ℂ] ℂ) : ∀ᶠ z in U, s (fderiv ℂ f z (v z)) = 0 := by
    have hh := hv (s ∘ f) ((s.analyticAt _).comp hf) (fst_zero_iff.mpr
      (h.mono fun z hz => by simp [hz.1]))
    filter_upwards [Germ.coe_eq.mp (congrArg TrivSqZeroExt.snd hh),
      hf.eventually_analyticAt.filter_mono hU] with z hz hz'
    rw [id_eq, fderiv_comp z s.differentiableAt hz'.differentiableAt, s.fderiv] at hz
    exact hz
  let b := finBasis ℂ F
  filter_upwards [eventually_all.mpr (fun i => h₁ (b.coord i).toContinuousLinearMap)] with z hz
  exact fun _ _ => ⟨v z, b.ext_elem_iff.mpr (fun i => by rw [map_zero]; exact hz i), hv' z⟩

public theorem tangent_complex {f : E → F} {g : E → ℂ} {x : E}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    ∀ᶠ z in 𝓝 x, f z = 0 → g z ≠ g x →
      ∃ v, fderiv ℂ f z v = 0 ∧ fderiv ℂ g z v ≠ 0 := by
  let t (p : E × ℂ) := p.1 + x
  let q z := (z - x, g z - g x)
  let s (p : E × ℂ) := (f (t p), g (t p) - g x - p.2)
  have ht : AnalyticAt ℂ t 0 := analyticAt_fst.add analyticAt_const
  have hs : AnalyticAt ℂ s 0 := by
    rw [show x = t 0 by simp [t]] at hf hg
    exact (hf.comp ht).prod (((hg.comp ht).sub analyticAt_const).sub analyticAt_snd)
  have hq : Tendsto q (𝓝 x) (𝓝 0) := by
    simpa using! ((tendsto_id (x := 𝓝 x)).sub_const x).prodMk_nhds
      (hg.continuousAt.tendsto.sub_const (g x))
  let L := ContinuousLinearMap.snd ℂ E ℂ
  have := FiniteDimensional.complete ℂ F
  filter_upwards [hq.eventually (tangent_linear hs L), hf.eventually_analyticAt,
    hg.eventually_analyticAt] with z hz af ag h0 hn
  have e : t (q z) = z := sub_add_cancel _ _
  obtain ⟨v, hv, hv'⟩ := hz (by simp [s, e, h0]; simp [q]) (sub_ne_zero.mpr hn)
  rw [← e] at af ag ⊢
  have dt : HasFDerivAt t (ContinuousLinearMap.fst ℂ E ℂ) (q z) := hasFDerivAt_fst.add_const _
  have ds : HasFDerivAt s _ (q z) := (af.differentiableAt.hasFDerivAt.comp _ dt).prodMk
    (((ag.differentiableAt.hasFDerivAt.comp _ dt).sub_const (g x)).sub L.hasFDerivAt)
  rw [ds.fderiv] at hv
  exact ⟨v.1, congrArg Prod.fst hv, ((sub_eq_zero.mp (congrArg Prod.snd hv)).trans hv').trans_ne one_ne_zero⟩

public theorem regular_isolated_complex {f : E → F} {x : E} (hf : AnalyticAt ℂ f x) :
    ∀ᶠ z in 𝓝 x, f z = 0 → Injective (fderiv ℂ f z) → z = x := by
  let b := finBasis ℂ E
  filter_upwards [eventually_all.mpr (fun i => tangent_complex hf
    ((b.coord i).toContinuousLinearMap.analyticAt _))] with z hz h0 hi
  refine b.ext_elem_iff.mpr fun i => ?_
  by_contra h
  obtain ⟨v, hv, hv'⟩ := hz i h0 h
  exact hv' (by rw [hi (hv.trans (map_zero _).symm), map_zero])

end OAI.NumberTheory.Transcendence.AnalyticTangent
