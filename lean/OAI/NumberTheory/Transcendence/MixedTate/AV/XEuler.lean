module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Analytic
public import OAI.NumberTheory.Transcendence.Geo.An.Smooth
import OAI.NumberTheory.Transcendence.Geo.An.IFT
import OAI.NumberTheory.Transcendence.Geo.Analytic.Montel
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Euler construction of local exponential with parameters

Given analytic addition in local coordinates, we construct exponential as
a (subsequence/ultrafilter) limit of `n` times the point in coordinates
`v/n`. The strict differentiability estimate controls the successive
increments, giving local boundedness and thus Montel convergence. Then
additivity comes from commutativity and differentiability of addition,
and we may extend globally by dyadic doubling.

The ambient target group isn't given any analytic structure yet; only its
topology on each fibre. The output is analytic in coordinates.

Then apply to families of complex points of algebraic groups; we get
local additive parametrizations.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace OAI.NumberTheory.Transcendence.AGp

namespace Euler

variable {M E : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {G : M → Type*} [∀ t, AddCommGroup (G t)] [∀ t, TopologicalSpace (G t)]

structure Law (G : M → Type*) [∀ t, AddCommGroup (G t)] [∀ t, TopologicalSpace (G t)]
    (center : M) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  plus : M × E × E → E
  emit : ∀ t, E → G t
  analytic : AnalyticAt ℂ plus (center,0,0)
  unit : ∀ᶠ p in 𝓝 (center,(0:E)), plus (p.1,p.2,0) = p.2 ∧ plus (p.1,0,p.2) = p.2
  hom : ∀ᶠ p in 𝓝 (center,0,0),
    emit p.1 (plus p) = emit p.1 p.2.1 + emit p.1 p.2.2
  cont : ∀ᶠ p in 𝓝 (center,(0:E)), ContinuousAt (emit p.1) p.2

namespace Law

variable {c : M} (L : Law G c E)

private lemma near_derivative : ∀ᶠ t in 𝓝 c,
    HasFDerivAt L.plus (fderiv ℂ L.plus (t,0,0)) (t,0,0) ∧
    ∀ x y, fderiv ℂ L.plus (t,0,0) (0,x,y) = x+y := by
  let := FiniteDimensional.complete ℂ E
  filter_upwards [
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually L.analytic.eventually_analyticAt,
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually L.unit.eventually_nhds]
    with t ht hu
  have dh := ht.differentiableAt.hasFDerivAt
  refine ⟨dh, fun x y => ?_⟩
  have d₁ := dh.comp (f := fun z => (t,z,0)) 0
    ((hasFDerivAt_const _ _).prodMk ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)))
  have d₂ := dh.comp (f := fun z => (t,0,z)) 0
    ((hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)))
  have hu' := (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hu
  rw [show ((0:M),x,y) = (0,x,0)+(0,0,y) by simp, map_add]
  exact congrArg₂ (· + ·)
    (DFunLike.congr_fun (d₁.unique ((hasFDerivAt_id _).congr_of_eventuallyEq
      (hu'.mono fun _ h => h.1))) x)
    (DFunLike.congr_fun (d₂.unique ((hasFDerivAt_id _).congr_of_eventuallyEq
      (hu'.mono fun _ h => h.2))) y)

private lemma increment {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ p in 𝓝 (c,0,0), ‖L.plus p - p.2.1 - p.2.2‖ ≤ ε * ‖p.2.2‖ := by
  have hD := L.analytic.hasStrictFDerivAt.isLittleO.bound h
  have ha := (continuousAt_fst (p := (c,(0:E),(0:E)))).tendsto
  have hb := ((continuousAt_snd (p := (c,(0:E),(0:E)))).fst).tendsto
  filter_upwards [(tendsto_id.prodMk_nhds (ha.prodMk_nhds
      (hb.prodMk_nhds tendsto_const_nhds))).eventually hD,
    (ha.prodMk_nhds hb).eventually L.unit]
  rintro ⟨t,x,y⟩ hm hu
  dsimp only [id_eq] at hm hu ⊢
  rw [hu.1, show (t,x,y) - (t,x,0) = (0,0,y) by simp,
    L.near_derivative.self_of_nhds.2] at hm
  simpa [Prod.norm_def] using hm

omit [FiniteDimensional ℂ E] in
private lemma emit_zero : ∀ᶠ t in 𝓝 c, L.emit t 0 = 0 := by
  filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually L.unit,
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually L.hom] with t hu he
  dsimp at hu he
  apply add_left_cancel (a := L.emit t 0)
  rw [add_zero]
  exact he.symm.trans (congrArg (L.emit t) hu.1)

/-- k steps of size v/n. -/
private def step (n : ℕ) : ℕ → M × E → E
| 0 => fun _ => 0
| k+1 => fun p => L.plus (p.1,step n k p,(n:ℂ)⁻¹ • p.2)

private def seq (n : ℕ) := L.step n n

private lemma estimate {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ p in 𝓝 (c,(0:E)), ∀ n : ℕ, 0 < n →
      AnalyticAt ℂ (L.seq n) p ∧
      ‖L.seq n p - p.2‖ ≤ ε * ‖p.2‖ ∧
      L.emit p.1 (L.seq n p) = n • L.emit p.1 ((n:ℂ)⁻¹ • p.2) := by
  let := FiniteDimensional.complete ℂ E
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp
    (L.analytic.eventually_analyticAt.and ((L.increment h).and L.hom))
  have : ∀ᶠ p in 𝓝 (c,(0:E)), (ε+1) * ‖p.2‖ < r :=
    (continuousAt_const.mul continuousAt_snd.norm).eventually_lt continuousAt_const (by simpa)
  filter_upwards [continuousAt_fst.tendsto.eventually L.emit_zero, Metric.ball_mem_nhds _ hr,
    this] with p he hp hp' n hn
  simp only [Metric.mem_ball, Prod.dist_eq, dist_zero_right, max_lt_iff] at hp
  let a := (n:ℂ)⁻¹ • p.2
  have hna : n • a = p.2 := by
    rw [← Nat.cast_smul_eq_nsmul ℂ]
    exact smul_inv_smul₀ (by exact_mod_cast hn.ne') _
  have hnorm : n * ‖a‖ = ‖p.2‖ := by
    conv_rhs => rw [← hna, ← Nat.cast_smul_eq_nsmul ℂ, norm_smul, Complex.norm_natCast]
  have ha : ‖a‖ < r := lt_of_le_of_lt (le_mul_of_one_le_left (norm_nonneg a)
    (show (1:ℝ) ≤ n by exact_mod_cast hn)) (hnorm ▸ hp.2)
  have aux (k : ℕ) (hk : k ≤ n) :
      AnalyticAt ℂ (L.step n k) p ∧
      ‖L.step n k p - k • a‖ ≤ ε * (k * ‖a‖) ∧
      L.emit p.1 (L.step n k p) = k • L.emit p.1 a := by
    induction k with
    | zero => simpa [step, he] using (analyticAt_const (v := (0:E)) (𝕜 := ℂ) (x := p))
    | succ k ih =>
      obtain ⟨hia,hib,hie⟩ := ih (by omega)
      have hk' : ‖L.step n k p‖ < r := calc
        _ ≤ _ := norm_le_norm_sub_add (L.step n k p) (k • a)
        _ ≤ ε * (k * ‖a‖) + k * ‖a‖ := add_le_add hib (norm_nsmul_le ..)
        _ = (ε+1) * (k * ‖a‖) := by ring
        _ ≤ (ε+1) * (n * ‖a‖) := by gcongr; omega
        _ < r := hnorm ▸ hp'
      obtain ⟨hplus,hinc,hhom⟩ := @hb (p.1,L.step n k p,a)
        (by simp [Metric.mem_ball, Prod.dist_eq, hp.1, hk', ha])
      simp only [step]
      refine ⟨hplus.comp (f := fun z : M × E => (z.1, L.step n k z, (n:ℂ)⁻¹ • z.2))
        (analyticAt_fst.prod (hia.prod
        (analyticAt_const.smul analyticAt_snd))), ?_, ?_⟩
      · rw [succ_nsmul, Nat.cast_succ]
        dsimp only at hinc
        rw [show L.plus (p.1, L.step n k p, (n:ℂ)⁻¹ • p.2) - (k • a + a) =
              (L.plus (p.1, L.step n k p, a) - L.step n k p - a) + (L.step n k p - k • a)
              by unfold a; abel]
        exact ((norm_add_le ..).trans (add_le_add hinc hib)).trans_eq (by ring)
      · rw [succ_nsmul, ← hie]
        exact hhom
  simpa only [seq, hna, hnorm] using aux n le_rfl

private abbrev F : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))

private lemma pos : ∀ᶠ n in F, 0 < n := (eventually_gt_atTop 0).filter_mono (Ultrafilter.of_le _)

private def lim (p : M × E) := limUnder F (fun n => L.seq n p)

private lemma bounded :
    ∀ᶠ p in 𝓝 (c,(0:E)), ∀ᶠ w in F ×ˢ 𝓝 p,
      DifferentiableAt ℂ (L.seq w.1) w.2 ∧ ‖L.seq w.1 w.2‖ ≤ 2 := by
  have : ∀ᶠ p in 𝓝 (c,(0:E)), ‖p.2‖ < 1 :=
    continuousAt_snd.norm.eventually_lt continuousAt_const (by simp)
  filter_upwards [((L.estimate one_pos).and this).eventually_nhds] with p hp
  filter_upwards [tendsto_fst.eventually pos, tendsto_snd.eventually hp]
  rintro ⟨n,q⟩ hn ⟨hq,hb⟩
  obtain ⟨ha,he,_⟩ := hq n hn
  refine ⟨ha.differentiableAt, le_trans (norm_le_norm_sub_add _ q.2) ?_⟩
  dsimp only at *
  linarith

private lemma analytic_lim [FiniteDimensional ℂ M] : AnalyticAt ℂ L.lim (c,0) :=
  Analytic.analyticAt_ultralim L.bounded.self_of_nhds

private lemma converge :
    ∀ᶠ p in 𝓝 (c,(0:E)), Tendsto (Function.uncurry L.seq) (F ×ˢ 𝓝 p) (𝓝 (L.lim p)) := by
  filter_upwards [L.bounded] with p hp using Analytic.tendsto_ultralim hp

private lemma estimate_lim {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ p in 𝓝 (c,(0:E)), ‖L.lim p - p.2‖ ≤ ε * ‖p.2‖ := by
  filter_upwards [L.estimate h, L.converge] with p he ht
  refine le_of_tendsto (((ht.comp (tendsto_id.prodMk tendsto_const_nhds)).sub_const p.2).norm) ?_
  filter_upwards [pos] with n hn using (he n hn).2.1

private lemma zero_lim : L.lim (c,0) = 0 := by
  simpa using (L.estimate_lim one_pos).self_of_nhds

private lemma deriv_lim : HasFDerivAt L.lim (.snd ℂ M E) (c,0) := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε h
  filter_upwards [L.estimate_lim h] with p hp
  simp only [L.zero_lim, sub_zero, ContinuousLinearMap.coe_snd', Prod.snd_sub]
  exact hp.trans (mul_le_mul_of_nonneg_left (by simp [Prod.norm_def]) h.le)

private lemma tendsto_emit :
    ∀ᶠ p in 𝓝 (c,(0:E)), ∀ s : ℕ → E, Tendsto s F (𝓝 p.2) →
      Tendsto (fun n : ℕ => n • L.emit p.1 ((n:ℂ)⁻¹ • s n)) F (𝓝 (L.emit p.1 (L.lim p))) := by
  have hc : Tendsto (fun p => (p.1,L.lim p)) (𝓝 (c,0)) (𝓝 (c,0)) := by
    simpa [L.zero_lim] using (continuousAt_fst.prodMk L.deriv_lim.continuousAt).tendsto
  filter_upwards [hc.eventually L.cont, L.converge, (L.estimate one_pos).eventually_nhds]
    with p hc' ht he s hs
  have hs' : Tendsto (fun n => (p.1,s n)) F (𝓝 p) := tendsto_const_nhds.prodMk_nhds hs
  refine (hc'.tendsto.comp (ht.comp (tendsto_id.prodMk hs'))).congr' ?_
  filter_upwards [pos, hs'.eventually he] with n hn h using (h n hn).2.2

private def localMap (t : M) (x : E) := L.emit t (L.lim (t,x))

private lemma local_add [∀ t, ContinuousAdd (G t)] [∀ t, T2Space (G t)] :
    ∀ᶠ p in 𝓝 (c,(0:E),(0:E)), L.localMap p.1 (p.2.1+p.2.2) =
      L.localMap p.1 p.2.1 + L.localMap p.1 p.2.2 := by
  have a := continuousAt_fst (p := (c,(0:E),(0:E)))
  have b := (continuousAt_snd (p := (c,(0:E),(0:E)))).fst
  have d := (continuousAt_snd (p := (c,(0:E),(0:E)))).snd
  have e : Tendsto (fun p => (p.1,p.2.1+p.2.2)) (𝓝 (c,0,0)) (𝓝 (c,(0:E))) := by
    simpa using (a.prodMk (b.add d)).tendsto
  filter_upwards [a.tendsto.eventually L.near_derivative,
    (a.tendsto.prodMk_nhds tendsto_const_nhds).eventually L.unit,
    (a.tendsto.prodMk_nhds tendsto_const_nhds).eventually L.hom.eventually_nhds,
    (a.prodMk b).tendsto.eventually L.tendsto_emit,
    (a.prodMk d).tendsto.eventually L.tendsto_emit,
    e.eventually L.tendsto_emit]
  rintro ⟨t,x,y⟩ ⟨hd,hD⟩ ⟨hu,_⟩ hh hx hy hs
  dsimp only at hd hD hu hh hx hy hs ⊢
  let u (n : ℕ) := (t,(n:ℂ)⁻¹ • x,(n:ℂ)⁻¹ • y)
  have ht : Tendsto (fun n : ℕ => (n:ℂ) • L.plus (u n)) F (𝓝 (x+y)) := by
    have hn : Tendsto (fun n : ℕ => ‖(n:ℂ)‖) F atTop := by
      simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).mono_left (Ultrafilter.of_le _)
    simpa [hu, hD, u] using hd.lim (0,x,y) hn
  refine tendsto_nhds_unique (hs _ ht)
    (((hx _ tendsto_const_nhds).add (hy _ tendsto_const_nhds)).congr' ?_)
  have ht' : Tendsto u F (𝓝 (t,0,0)) := by
    have z := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).mono_left (Ultrafilter.of_le _)
    refine tendsto_const_nhds.prodMk_nhds (Tendsto.prodMk_nhds ?_ ?_)
    · simpa using z.smul_const x
    · simpa using z.smul_const y
  filter_upwards [pos, ht'.eventually hh] with n hn he
  rw [inv_smul_smul₀ (by exact_mod_cast hn.ne'), ← smul_add]
  exact congrArg (n • ·) he.symm

end Law

omit [FiniteDimensional ℂ E] in
/-- Extend an additive map defined locally on a ball, by doubling. -/
theorem extend_local {H : Type*} [AddCommGroup H] {f : E → H} {r : ℝ} (hr : 0 < r)
    (h : ∀ x y, ‖x‖ < r → ‖y‖ < r → f (x+y) = f x + f y) :
    ∃ g : E →+ H, ∀ x, ‖x‖ < r → g x = f x := by
  let u (n : ℕ) (x : E) := ((2:ℂ)⁻¹ ^ n) • x
  let seq (n : ℕ) (x : E) := (2^n : ℕ) • f (u n x)
  have small (x : E) : ∀ᶠ n in atTop, ‖u n x‖ < r := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (x := (2:ℂ)⁻¹) (by norm_num)).smul_const x
    exact ht.norm.eventually_lt tendsto_const_nhds (by simpa)
  have stable (x : E) (n) (hn : ‖u n x‖ < r) :
      ∀ᶠ m in atTop, seq m x = seq n x := by
    filter_upwards [eventually_ge_atTop n] with m hm
    suffices ‖u m x‖ < r ∧ seq m x = seq n x from this.2
    induction m, hm using Nat.le_induction with
    | base => exact ⟨hn,rfl⟩
    | succ m _ ih =>
      have eq : u (m+1) x = (2:ℂ)⁻¹ • u m x := by simp only [u, pow_succ', mul_smul]
      have b : ‖u (m+1) x‖ < r := by
        rw [eq, norm_smul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)) ih.1
      have e' : u (m+1) x + u (m+1) x = u m x := by
        rw [eq, ← add_smul]
        norm_num
      refine ⟨b, Eq.trans ?_ ih.2⟩
      unfold seq
      rw [pow_succ, mul_smul, two_smul, ← h _ _ b b, e']
  have (x : E) : ∃ z, ∀ᶠ m in atTop, seq m x = z := by
    obtain ⟨n,hn⟩ := (small x).exists
    exact ⟨_,stable x n hn⟩
  choose g hg using this
  have add x y : g (x+y) = g x + g y := by
    obtain ⟨n,h₁,h₂,h₃,h₄,h₅⟩ :=
      ((hg x).and ((hg y).and ((hg (x+y)).and ((small x).and (small y))))).exists
    rw [← h₁, ← h₂, ← h₃]
    unfold seq
    rw [← smul_add, ← h _ _ h₄ h₅]
    simp [u]
  refine ⟨.mk' g add, fun x hx => ?_⟩
  obtain ⟨m,hm,he⟩ := ((hg x).and (stable x 0 (by simpa [u]))).exists
  change g x = _
  simpa [seq, u] using hm.symm.trans he

/-- Change coordinates from local addition to ordinary addition. -/
theorem Law.linearize [FiniteDimensional ℂ M] [∀ t, ContinuousAdd (G t)] [∀ t, T2Space (G t)]
    {c : M} (L : Law G c E) :
    ∃ (u : M × E → E) (f : ∀ t, E →+ G t),
      u (c,0) = 0 ∧ AnalyticAt ℂ u (c,0) ∧
      HasFDerivAt u (.snd ℂ M E) (c,0) ∧
      ∀ᶠ p in 𝓝 (c,0), L.emit p.1 (u p) = f p.1 p.2 := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp L.local_add
  have (t : M) : ∃ g : E →+ G t, dist t c < r →
      ∀ x, ‖x‖ < r → g x = L.localMap t x := by
    by_cases ht : dist t c < r
    · obtain ⟨g,hg⟩ := extend_local (f := L.localMap t) hr (fun x y hx hy =>
        @hb (t,x,y) (by simp [Metric.mem_ball, Prod.dist_eq, ht, hx, hy]))
      exact ⟨g,fun _ => hg⟩
    · exact ⟨0,fun he => (ht he).elim⟩
  choose f hf using this
  refine ⟨_,f,L.zero_lim,L.analytic_lim,L.deriv_lim,?_⟩
  filter_upwards [Metric.ball_mem_nhds _ hr] with p hp
  simp only [Metric.mem_ball, Prod.dist_eq, dist_zero_right, max_lt_iff] at hp
  exact (hf _ hp.1 _ hp.2).symm

end Euler


/-! ## Parametrized holomorphic charts on algebraic groups -/

open Analytic AlgebraicGeometry

variable {S : Scheme.{0}} {G : AGp S} {B : Type} {b : B → S.pt ℂ}

/-- Total space of points over varying parameters, with induced topology and plots. -/
structure Total (G : AGp S) (b : B → S.pt ℂ) where
  base : B
  pt : G.pt (b base)

namespace Total

def val (p : Total G b) := (p.base,p.pt.val)

variable [TopologicalSpace B] [Plots B]
instance : TopologicalSpace (Total G b) := .induced val inferInstance
instance : Plots (Total G b) := Plots.induced val

variable {N : Type*} [TopologicalSpace N] [Plots N] {x : N}

/-- Construct by checking the two components. -/
lemma hol_iff {p : N → Total G b} :
    HolAt p x ↔ HolAt (fun y => (p y).base) x ∧ PtAt .hol (fun y => (p y).pt) x :=
  (regAt_induced_iff val ⟨rfl⟩).trans regAt_prod

lemma hol_base {p : Total G b} : HolAt base p :=
  (hol_iff.mp regAt_id).1

lemma hol_pt {p : Total G b} : PtAt .hol pt p :=
  (hol_iff.mp regAt_id).2

lemma hol_mk {t : N → B} {p : ∀ y, G.pt (b (t y))} (ht : HolAt t x) (hp : PtAt .hol p x) :
    HolAt (fun y => (⟨t y, p y⟩ : Total G b)) x :=
  hol_iff.mpr ⟨ht,hp⟩

lemma hol_fiber {t : B} {p : G.pt (b t)} : HolAt (mk t : _ → Total G b) p :=
  hol_mk regAt_const (PtAt.iff_regAt.mpr regAt_id)


variable {c : B}

lemma hol_zero (hb : HolAt b c) : HolAt (fun t => (⟨t,0⟩ : Total G b)) c :=
  hol_mk regAt_id (PtAt.zero _ hb)

lemma iso_add {s : ∀ t, G.pt (b t)} {p : Total G b} (hs : PtAt .hol s p.base) :
    HolIsoAt (fun q : Total G b => (⟨q.base,q.pt + s q.base⟩ : Total G b)) p := by
  refine ⟨hol_mk hol_base (hol_pt.add (hs.comp hol_base)),
    fun q => ⟨q.base,q.pt - s q.base⟩,
    hol_mk hol_base (hol_pt.sub (PtAt.comp (p := s) (f := base) (by exact hs) hol_base)), ?_, ?_⟩ <;>
    exact .of_forall fun _ => by simp

end Total

variable {E : Type}

/-- Uncurry a family of maps into the total space. -/
def joint (f : ∀ t, E → G.pt (b t)) (p : B × E) : Total G b := ⟨p.1,f p.1 p.2⟩

variable {c : B}

section

variable [TopologicalSpace B] [Plots B] [TopologicalSpace E] [Plots E]
  {f : ∀ t, E → G.pt (b t)} {v : E}

lemma joint_hol_iff {p : B × E} :
    HolAt (joint f) p ↔ PtAt .hol (fun q => f q.1 q.2) p :=
  Total.hol_iff.trans (and_iff_right regAt_fst)

lemma hol_of_joint (h : HolAt (joint f) (c,v)) : HolAt (f c) v :=
  PtAt.iff_regAt.mp ((joint_hol_iff.mp h).comp
    (f := fun x => (c,x)) (regAt_const.prodMk regAt_id))

lemma joint_inverse (h : HolIsoAt (joint f) (c,v)) :
    ∃ g : Total G b → E, HolAt g ⟨c,f c v⟩ ∧
      (∀ᶠ p in 𝓝 (c,v), g (joint f p) = p.2) ∧
      ∀ᶠ p in 𝓝 (⟨c,f c v⟩ : Total G b), f p.base (g p) = p.pt := by
  obtain ⟨u,hu,hl,hr⟩ := h.exists_inverse
  refine ⟨fun p => (u p).2,hu.snd,hl.mono fun _ hp => congrArg Prod.snd hp,?_⟩
  filter_upwards [hr] with p hp
  change joint f (u p) = p at hp
  generalize u p = x at *
  subst p
  rfl

lemma iso_of_joint (h : HolIsoAt (joint f) (c,v)) : HolIsoAt (f c) v := by
  obtain ⟨g,hg,hl,hr⟩ := joint_inverse h
  exact ⟨hol_of_joint h.holAt, fun x => g ⟨c,x⟩,
    hg.comp (f := Total.mk c) Total.hol_fiber,
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hl,
    Total.hol_fiber.continuousAt.tendsto.eventually hr⟩

end

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [Plots E] [IsHolModel E] [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
/-- For additive parametrizations we can leave the chart. -/
lemma global_joint [TopologicalSpace B] [Plots B] (f : ∀ t, E →+ G.pt (b t))
    (h : HolIsoAt (joint (fun t => f t)) (c,0)) (v : E) :
    HolIsoAt (joint (fun t => f t)) (c,v) := by
  have hv : PtAt .hol (fun t => f t v) c := by
    have ht : Tendsto (fun n : ℕ => (c,(n:ℂ)⁻¹ • v)) atTop (𝓝 (c,0)) :=
      tendsto_const_nhds.prodMk_nhds (by
        simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).smul_const v)
    obtain ⟨n,hn,he⟩ := ((eventually_gt_atTop 0).and (ht.eventually h.holAt.eventually)).exists
    have he' := (joint_hol_iff.mp he).comp (f := fun t => (t,_)) (regAt_id.prodMk regAt_const)
    exact (he'.nsmul n).congr (.of_forall fun t => by
      rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (by exact_mod_cast hn.ne')])
  let u (p : B × E) := (p.1,p.2-v)
  have hu : HolIsoAt u (c,v) :=
    ⟨regAt_fst.prodMk (regAt_snd.sub regAt_const), fun p => (p.1,p.2+v),
      regAt_fst.prodMk (regAt_snd.add regAt_const),
      .of_forall fun _ => by simp [u],
      .of_forall fun _ => by simp [u]⟩
  rw [← sub_self v] at h
  refine ((Total.iso_add (s := fun t => f t v) (by exact hv)).comp
    (h.comp (f := u) hu)).congr (.of_forall fun p => ?_)
  simp [u, joint]
  exact sub_add_cancel _ _

variable [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [Plots B] [IsHolModel B] [FiniteDimensional ℂ B]

/-- Change a family of charts to additive charts. -/
lemma exists_add_joint {f : ∀ t, E → G.pt (b t)}
    (hf : HolIsoAt (joint f) (c,0)) (hz : ∀ᶠ t in 𝓝 c, f t 0 = 0) :
    ∃ h : ∀ t, E →+ G.pt (b t), HolIsoAt (joint (fun t => h t)) (c,0) := by
  obtain ⟨g,hg,hl,hr⟩ := joint_inverse hf
  let s (p : B × E × E) : Total G b := ⟨p.1,f p.1 p.2.1 + f p.1 p.2.2⟩
  have h0 : s (c,0,0) = ⟨c,f c 0⟩ := by
    change Total.mk c (f c 0 + f c 0) = _
    rw [hz.self_of_nhds, add_zero]
  have hs : HolAt s (c,0,0) :=
    Total.hol_mk (x := (c,(0:E),(0:E))) (t := Prod.fst) regAt_fst
      (((joint_hol_iff.mp hf.holAt).comp (z := (c,(0:E),(0:E))) (f := fun p => (p.1,p.2.1))
        (regAt_fst.prodMk regAt_snd.fst)).add
      ((joint_hol_iff.mp hf.holAt).comp (z := (c,(0:E),(0:E))) (f := fun p => (p.1,p.2.2))
        (regAt_fst.prodMk regAt_snd.snd)))
  rw [← h0] at hg hr
  let L : Euler.Law (fun t => G.pt (b t)) c E :=
    { plus := g ∘ s
      emit := f
      analytic := (hg.comp hs).analyticAt
      unit := by
        filter_upwards [hl,continuousAt_fst.tendsto.eventually hz] with p hp he
        change g ⟨p.1,f p.1 p.2 + f p.1 0⟩ = _ ∧ g ⟨p.1,f p.1 0 + f p.1 p.2⟩ = _
        rw [he, add_zero, zero_add]
        exact ⟨hp,hp⟩
      hom := hs.continuousAt.tendsto.eventually hr
      cont := hf.holAt.eventually.mono fun _ h => (hol_of_joint h).continuousAt }
  obtain ⟨u,h,he,ha,hd,hh⟩ := L.linearize
  have hu : HolIsoAt (fun p => (p.1,u p)) (c,0) := by
    let := FiniteDimensional.complete ℂ E
    refine .of_fderiv_bijective (regAt_fst.prodMk (holAt_of_analyticAt ha)) ?_
    rw [((hasFDerivAt_fst ..).prodMk hd).fderiv]
    exact Function.bijective_id
  refine ⟨h, (HolIsoAt.comp (g := joint f) (by simpa only [he]) hu).congr ?_⟩
  exact hh.mono fun p hp => congrArg (Total.mk p.1) hp

/-- Local additive parametrization of a holomorphic family.
Neither projectivity nor connectedness is needed. -/
theorem exists_joint (G : AGp S) [Smooth G.alg.π] (hb : HolAt b c) :
    ∃ n, ∃ f : ∀ t, Cn n →+ G.pt (b t), HolIsoAt (joint (fun t => f t)) (c,0) := by
  classical
  let z t := (0 : G.pt (b t)).val
  let n := G.alg.π.rdim (z c).support
  obtain ⟨e,hx,he⟩ := (G.alg.π.smoothAt (z c).support).exists_ptChart
  let a t := (e (z t)).2
  have hz : HolAt z c := PtAt.zero _ hb
  have ha : HolAt a c := ((e.regAt hx).comp hz).snd
  let u (p : B × Cn n) := (b p.1,p.2 + a p.1)
  have uz t : u (t,0) = e (z t) :=
    Prod.ext ((pt.property _).symm.trans (he _).symm) (zero_add _)
  have u0 : u (c,0) ∈ e.target := by rw [uz]; exact e.map_source hx
  let f (t : B) (v : Cn n) : G.pt (b t) :=
    if h : u (t,v) ∈ e.target then
      G.mkPt (e.symm (u (t,v))) (by rw [← he, e.right_inv h])
    else 0
  have val t v (h : u (t,v) ∈ e.target) : (f t v).val = e.symm (u (t,v)) := by
    unfold f
    rw [dite_eq_left h]; rfl
  have hu : HolAt u (c,0) :=
    (hb.comp (x := (c,(0:Cn n))) (f := Prod.fst) regAt_fst).prodMk
      (regAt_snd.add (ha.comp (x := (c,(0:Cn n))) (f := Prod.fst) regAt_fst))
  have h0 : ∀ᶠ t in 𝓝 c, f t 0 = 0 := by
    filter_upwards [hz.continuousAt.tendsto.eventually (e.open_source.eventually_mem hx)] with t ht
    apply pt.ext
    rw [val _ _ (by rw [uz]; exact e.map_source ht), uz, e.left_inv ht]
  refine ⟨n,exists_add_joint ?_ h0⟩
  have hh := hu.continuousAt.tendsto.eventually (e.open_target.eventually_mem u0)
  let g (p : Total G b) := (p.base,(e p.pt.val).2 - a p.base)
  have hx' : (joint f (c,0)).pt.val ∈ e.source := by
    change (f c 0).val ∈ _
    rw [h0.self_of_nhds]; exact hx
  refine ⟨joint_hol_iff.mpr ?_, g, ?_, ?_, ?_⟩
  · exact ((e.symm.regAt u0).comp hu).congr (hh.mono fun p hp => (val _ _ hp).symm)
  · have h₁ := (e.regAt hx').comp
      (x := joint f (c,0)) (f := fun p => p.pt.val) Total.hol_pt.val
    have h₂ := ha.comp (x := joint f (c,0)) (f := Total.base) Total.hol_base
    have h₃ := h₁.snd.sub h₂
    exact Total.hol_base.prodMk h₃
  · filter_upwards [hh] with p hp
    refine Prod.ext rfl ?_
    change (e (f p.1 p.2).val).2 - a p.1 = p.2
    rw [val _ _ hp, e.right_inv hp]
    exact add_sub_cancel_right _ _
  · filter_upwards [Total.hol_pt.val.continuousAt.tendsto.eventually
      (e.open_source.eventually_mem hx')] with p hp
    have hu' : u (g p) = e p.pt.val :=
      Prod.ext ((pt.property _).symm.trans (he _).symm) (sub_add_cancel _ _)
    have he' : f (g p).1 (g p).2 = p.pt := by
      apply pt.ext
      rw [val, hu', e.left_inv hp]
      rw [hu']
      exact e.map_source hp
    exact congrArg (Total.mk p.base) he'

end OAI.NumberTheory.Transcendence.AGp
