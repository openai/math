module

public import OAI.NumberTheory.Transcendence.MixedTate.PathSpan.IndepSpec
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Polarization and continuation of relations on pole holonomies

For a complex differentiable function P of two tuples of holomorphic functions with
analytic continuation, a relation P(H(z), conj H(z)) = 0 near the base point implies
P(H(γ), conj H(δ)) = 0 after arbitrary independent continuations. We prove and
specialize this for the path holonomies of the twice-punctured line.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.PathSpan

open Curves Set Topology Filter
open scoped ComplexConjugate

namespace Mono

abbrev plane := poleDomain standard

def base : plane := ⟨2⁻¹, (domain_std _).mpr (by constructor <;> norm_num)⟩

local instance plane_loc : LocallyPathConnectedSpace plane := IsAnalyticCurve.locally

variable {y z : plane} {γ : πpath base y}

/-- Germ on the plane continuing a path function. -/
def Branch {E : Type} (f : PathFn base E) {y : plane} (γ : πpath base y)
    (g : ℂ → E) : Prop := Continues f γ (fun z => g z)

section Branch
variable {E E' : Type} {f : PathFn base E} {g : ℂ → E}

lemma Branch.self (h : Branch @f γ g) : g y = f γ := Continues.self h

lemma Branch.comp (h : Branch @f γ g) (p : E → E') :
    Branch (fun _ δ => p (f δ)) γ (fun x => p (g x)) :=
  Continues.comp h p

lemma map_plane (y : plane) : Filter.map Subtype.val (𝓝 y) = 𝓝 (y : ℂ) :=
  (poleDomain_open standard).isOpenEmbedding_subtypeVal.map_nhds_eq _

lemma Branch.unique {g' : ℂ → E} (h : Branch @f γ g) (h' : Branch @f γ g') :
    g =ᶠ[𝓝 (y : ℂ)] g' := by
  rw [← map_plane]
  exact Continues.unique h h'

lemma Branch.congr {g' : ℂ → E} (h : Branch @f γ g)
    (e : g =ᶠ[𝓝 (y : ℂ)] g') : Branch @f γ g' :=
  Continues.congr h ((continuous_subtype_val.tendsto y).eventually e)

lemma Branch.iff {g' : ℂ → E} (h : Branch @f γ g) :
    Branch @f γ g' ↔ g =ᶠ[𝓝 (y : ℂ)] g' := ⟨h.unique,h.congr⟩

end Branch

def HolBranches {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : PathFn base E) : Prop :=
  ∀ {y} (γ : πpath base y), ∃ g, Branch @f γ g ∧
    ∀ᶠ z in 𝓝 (y : ℂ), DifferentiableAt ℂ g z

lemma germ_loc_const {g : ℂ → ℂ} {z} (h : AnalyticAt ℂ g z) :
    ∀ᶠ w in 𝓝 z, g =ᶠ[𝓝 w] 0 ↔ g =ᶠ[𝓝 z] 0 := by
  by_cases e : g =ᶠ[𝓝 z] 0
  · filter_upwards [e.eventuallyEq_nhds] with w hw
    exact iff_of_true hw e
  filter_upwards [eventually_nhdsWithin_iff.mp
    (h.eventually_eq_zero_or_eventually_ne_zero.resolve_left e)] with w hw
  by_cases eq : w = z
  · rw [eq]
  exact iff_of_false (fun h => hw eq h.self_of_nhds) e

lemma HolBranches.identity {f : PathFn base ℂ} (hf : HolBranches @f)
    (h : Branch @f (.refl base) 0) (γ : πpath base y) :
    f γ = 0 := by
  suffices h' : Branch @f γ 0 from h'.self.symm
  rw [PathFn.constant (F := fun _ δ => Branch @f δ 0)]
  · exact h
  intro z δ
  obtain ⟨g,hg,hd⟩ := hf δ
  obtain ⟨U,hU,hcont⟩ := Continues.propagate hg
  have ev := (continuous_subtype_val.tendsto z).eventually
    (germ_loc_const (Complex.analyticAt_iff_eventually_differentiableAt.mpr hd))
  refine ⟨_, inter_mem hU ev, fun w p hp => ?_⟩
  have hw : Branch @f (δ.trans (.mk p)) g := hcont _ (fun t => (hp t).1)
  apply propext
  beta_reduce
  rw [hg.iff,hw.iff]
  simpa using (hp 1).2

variable {ι : Type} [Fintype ι]

lemma polarize {g : ℂ → ι → ℂ} {c : ℂ}
    (hd : ∀ᶠ z in 𝓝 c, DifferentiableAt ℂ g z)
    {P : (ι → ℂ) × (ι → ℂ) → ℂ} (hP : Differentiable ℂ P)
    (h : ∀ᶠ z in 𝓝 c, P (g z, star (g z)) = 0) :
    ∀ᶠ u : ℂ × ℂ in 𝓝 (c,c), P (g u.1, star (g u.2)) = 0 := by
  let i := Complex.I
  let L (u : ℂ × ℂ) (t : ℂ) := u.1 + (i-t)/(2*i) * (u.2-u.1)
  have env : ∀ᶠ u in 𝓝 (c,c), ∀ t ∈ Metric.closedBall 0 2,
      DifferentiableAt ℂ g (L u t) ∧ P (g (L u t), star (g (L u t))) = 0 := by
    apply (isCompact_closedBall ..).eventually_forall_of_forall_eventually
    intro t _
    have ct : Continuous (fun z : (ℂ × ℂ) × ℂ => L z.1 z.2) := by unfold L; fun_prop
    have ct' : Tendsto (fun z : (ℂ × ℂ) × ℂ => L z.1 z.2) (𝓝 ((c,c),t)) (𝓝 c) := by
      simpa [L] using ct.tendsto ((c,c),t)
    exact ct'.eventually (hd.and h)
  filter_upwards [env] with u hu
  let f := fun t => P (g (L u t), star (g (L u (conj t))))
  have der (t : ℂ) (ht : t ∈ Metric.ball 0 2) :
      DifferentiableAt ℂ (g ∘ L u) t :=
    (hu t (Metric.ball_subset_closedBall ht)).1.comp t (by unfold L; fun_prop)
  have df : DifferentiableOn ℂ f (Metric.ball 0 2) := by
    intro t ht
    exact ((hP _).comp t ((der t ht).prodMk
      (differentiableAt_star_conj_iff.mpr (der _ (by simpa [Metric.mem_ball] using ht))))).differentiableWithinAt
  have freq : ∃ᶠ t in 𝓝[≠] (0:ℂ), f t = 0 := by
    intro hn
    have hc : Tendsto Complex.ofReal (𝓝[≠] 0) (𝓝[≠] 0) := by
      rw [← Complex.ofReal_zero]
      exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds)
        (eventually_mem_nhdsWithin.mono fun _ h => Complex.ofReal_injective.ne h)
    obtain ⟨t,ne,small⟩ := (hc.eventually (hn.and
      (mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<2))))).exists
    exact ne (by simpa [f] using (hu _ small).2)
  have zero : f i = 0 := (df.analyticOnNhd Metric.isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball _ _).isPreconnected (by simp) freq (show i ∈ Metric.ball 0 2 by
      simp [i,Metric.mem_ball])
  simpa [f,L,i, ← two_mul] using zero

/-- Independent analytic continuation after polarization. -/
lemma continue_pair {f : PathFn base (ι → ℂ)} (hf : HolBranches @f)
    {P : (ι → ℂ) × (ι → ℂ) → ℂ} (hP : Differentiable ℂ P)
    (h : Branch (fun _ δ => P (f δ, star (f δ))) (.refl base) 0)
    (γ : πpath base y) (δ : πpath base z) :
    P (f γ, star (f δ)) = 0 := by
  obtain ⟨g,hg,hd⟩ := hf (.refl base)
  have pol := polarize hd hP ((hg.comp (fun a => P (a,star a))).unique h)
  have left : ∀ᶠ t in 𝓝 (base : ℂ), P (f γ, star (g t)) = 0 := by
    have he : ∀ᶠ t in 𝓝 (base : ℂ), ∀ᶠ s in 𝓝 (base : ℂ), P (g s, star (g t)) = 0 := by
      rw [nhds_prod_eq] at pol
      obtain ⟨u,hu,v,hv,sub⟩ := mem_prod_iff.mp pol
      filter_upwards [hv] with t ht
      filter_upwards [hu] with s hs
      exact sub (show (s,t) ∈ u ×ˢ v from ⟨hs,ht⟩)
    filter_upwards [he] with t ht
    let p (a) := P (a, star (g t))
    have branch : HolBranches (fun _ δ => p (f δ)) := by
      intro y δ
      obtain ⟨k,hk,dk⟩ := hf δ
      exact ⟨_,hk.comp p,dk.mono fun s ds =>
        (hP _).comp s (ds.prodMk (differentiableAt_const _))⟩
    exact branch.identity ((hg.comp p).congr ht) γ
  let q (a : ι → ℂ) := conj (P (f γ, star a))
  have branch : HolBranches (fun _ δ => q (f δ)) := by
    intro z δ
    obtain ⟨k,hk,dk⟩ := hf δ
    refine ⟨_,hk.comp q,dk.mono fun t dt => ?_⟩
    have dp := (hP _).comp _ ((differentiableAt_const (f γ)).prodMk dt.star_conj)
    simpa [q,Function.comp_def] using dp.conj_conj
  have hq : Branch (fun _ δ => q (f δ)) (.refl base) 0 :=
    (hg.comp q).congr (left.mono fun t ht => by simp [q,ht])
  simpa [q] using branch.identity hq δ

open Analytic

lemma branches_pi {f : PathFn base (ι → ℂ)}
    (h : ∀ i, HolBranches (fun _ δ => f δ i)) : HolBranches @f := by
  intro y γ
  choose g hg hd using fun i => h i γ
  refine ⟨fun t i => g i t, ?_, ?_⟩
  · choose U hU hcont using hg
    refine ⟨⋂ i, U i, iInter_mem.mpr hU, fun _ p hp => ?_⟩
    funext i
    exact hcont i p (fun t => mem_iInter.mp (hp t) i)
  · filter_upwards [eventually_all.mpr hd] with t ht
    exact differentiableAt_pi.mpr ht

lemma branches_iter (l) :
    HolBranches (fun _ δ => iteratedIntegral δ l) := by
  classical
  intro y γ
  obtain ⟨g,hg,-⟩ := iteratedIntegral_deriv γ l
  let p (z : ℂ) : plane := if h : z ∈ plane then ⟨z,h⟩ else base
  have eq (z : plane) : p z = z := by simp [p,z.property]
  refine ⟨g ∘ p, hg.congr (by simp [eq]), ?_⟩
  rw [← map_plane, eventually_map]
  filter_upwards [hg.exists_eventually] with z hz
  obtain ⟨δ,hδ⟩ := hz
  have hp : HolAt p z := by
    apply regAt_subtype.mpr
    apply regAt_id.congr
    filter_upwards [(poleDomain_open standard).mem_nhds z.property] with w hw
    simp [p,show w ∈ plane from hw]
  exact ((iteratedIntegral_deriv _ _).deriv hδ hp (eq z)).differentiableAt

abbrev Slot (L : ℕ) := Word Bool L
abbrev Vec (L : ℕ) := Slot L → ℂ

abbrev hol (L : ℕ) {x y : plane} (γ : πpath x y) := poleHolonomy standard (.fin L) γ

def input (L : ℕ) : PathFn base (Vec L) := fun _ γ => (hol L γ).coeff

lemma input_val (L) (γ : πpath base y) (w : Slot L) :
    input L γ w = iteratedIntegral γ (w.val.map (poleForm standard)) := by
  rw [input, Series.coeff_eq]
  exact holonomy_apply _ _ w.isLe

lemma branches_input (L) : HolBranches (fun _ δ => input L δ) := by
  apply branches_pi
  intro i
  simp_rw [input_val]
  exact branches_iter _

variable {L : ℕ}

/-- Complexified formula for `Atlas.fn` in holonomy coordinates. -/
structure Model (A : Atlas L) where
  fn (k : ℕ) : Vec L × Vec L → ℂ
  diff (k) : Differentiable ℂ (fn k)
  diag (k) (hk : k+2 ≤ L) {y : plane} (γ : πpath base y) :
    fn k (input L γ, star (input L γ)) = A.fn k y

lemma Branch.realizable {E : Type} {f : PathFn base E} {g : ℂ → E}
    (h : Branch @f γ g) :
    ∀ᶠ z in 𝓝 y, ∃ δ : πpath base z, f δ = g z := by
  filter_upwards [Continues.exists_eventually h] with z hz
  obtain ⟨_,hδ⟩ := hz
  exact ⟨_,hδ.self.symm⟩

variable {A : Atlas L}

lemma Model.continuous (M : Model A) (k) (hk : k+2 ≤ L) : ContinuousOn (A.fn k) halfDisk := by
  suffices ∀ y : plane, ContinuousAt (A.fn k) (y : ℂ) by
    intro z hz
    obtain ⟨nz,lt⟩ := half_norm hz
    exact (this ⟨z,(domain_std z).mpr ⟨nz,by rintro rfl; simp at lt⟩⟩).continuousWithinAt
  intro y
  obtain ⟨g,hg,d⟩ := branches_input L (γ := (⟦PathConnectedSpace.somePath base y⟧))
  have c := d.self_of_nhds.continuousAt
  apply (((M.diff k) _).continuousAt.comp (c.prodMk_nhds c.star)).congr
  rw [← map_plane]
  apply eventually_map.mpr
  filter_upwards [hg.realizable] with z hz
  obtain ⟨δ,e⟩ := hz
  rw [Function.comp_apply, ← e, M.diag k hk δ]

def one (h : 1 ≤ L) (b : Bool) : Slot L := ⟨[b],h⟩

def logHalf := Complex.log (base : ℂ)

def atLog (h : 1 ≤ L) (x : Vec L × Vec L) (b c : Bool) : ℂ :=
  if c then x.2 (one h b) + conj logHalf else x.1 (one h b) + logHalf

lemma exp_log (A : Atlas L) (h : 1 ≤ L) (γ : πpath base y) (b : Bool) :
    Complex.exp (input L γ (one h b) + logHalf) = if b then 1 - (y:ℂ) else y := by
  have nb : (base:ℂ) ≠ 0 := (domain_std _).mp base.property |>.1
  rw [Complex.exp_add, logHalf, Complex.exp_log nb, input, Series.coeff_eq, hol, one,
    Atlas.pole_finite _ _ h, A.exp]
  cases b <;> simp [base]
  ring

lemma small {g : ℂ → Vec L} (h : 1 ≤ L)
    (hg : Branch (fun _ δ => input L δ) (.refl base) g)
    (cg : ContinuousAt g (base:ℂ)) :
    ∀ᶠ z in 𝓝 (base:ℂ), ∀ b, (g z (one h b) + logHalf).im ∈ Set.Ioo (-Real.pi) Real.pi := by
  rw [eventually_all]
  intro b
  apply (show ContinuousAt (fun z => (g z (one h b) + logHalf).im) (base:ℂ) from
    Complex.continuous_im.continuousAt.comp ((continuousAt_pi.mp cg _).add continuousAt_const))
  apply isOpen_Ioo.mem_nhds
  have hc : logHalf.im = 0 := by
    rw [logHalf, show (base:ℂ) = ((2⁻¹ : ℝ):ℂ) by simp [base], ← Complex.ofReal_log (by norm_num)]
    rfl
  simp [hg.self, input_val, one, hc, Real.pi_pos]

namespace Model

variable (M : Model A)

def point (h : 1 ≤ L) (m : ℕ) (x : Vec L × Vec L) : Fiber m → ℂ
  | .inl (b,c) => atLog h x b c
  | .inr k => M.fn k x

lemma point_diff (h : 1 ≤ L) (m : ℕ) : Differentiable ℂ (M.point h m) := by
  apply differentiable_pi.mpr
  rintro (⟨b,c⟩ | k)
  · cases c <;> simp [point,atLog] <;> fun_prop
  · exact M.diff _

lemma diag_point (h : 1 ≤ L) (m : ℕ) (hm : m+1 ≤ L) (γ : πpath base y)
    (hs : ∀ b, (input L γ (one h b) + logHalf).im ∈ Set.Ioo (-Real.pi) Real.pi) :
    M.point h m (input L γ,star (input L γ)) = record A m y := by
  funext i
  rcases i with ⟨b,c⟩|k
  · have e := Complex.log_exp (hs b).1 (hs b).2.le
    rw [exp_log A] at e
    cases c <;> simp [point, record, atLog, recordLogs, e]
  · exact M.diag _ (by omega) γ

open MvPolynomial (aeval)

lemma test_diff (h : 1 ≤ L) (m : ℕ) (p : MvPolynomial (Fiber m) ℂ) :
    Differentiable ℂ (fun x => aeval (M.point h m x) p) := by
  induction p using MvPolynomial.induction_on with
  | C => simp
  | add _ _ a b => simp only [map_add]; exact a.add b
  | mul_X _ i a =>
    simp only [map_mul,MvPolynomial.aeval_X]
    exact a.mul (differentiable_pi.mp (M.point_diff h m) i)

def samplePoint (h : 1 ≤ L) (m : ℕ) (γ : πpath base y) (δ : πpath base z) :=
  M.point h m (input L γ, star (input L δ))

lemma vanish (h : 1 ≤ L) (m : ℕ) (hm : m+1 ≤ L) (p : MvPolynomial (Fiber m) ℂ)
    (hp : ∀ z ∈ halfDisk, aeval (record A m z) p = 0)
    (γ : πpath base y) (δ : πpath base z) :
    aeval (M.samplePoint h m γ δ) p = 0 := by
  refine continue_pair (branches_input L) (M.test_diff h m p) ?_ γ δ
  obtain ⟨g,hg,d⟩ := branches_input L (.refl base)
  refine (hg.comp (fun x => aeval (M.point h m (x,star x)) p)).congr ?_
  rw [← map_plane]
  apply eventually_map.mpr
  have ev := continuous_subtype_val.tendsto base
  filter_upwards [hg.realizable, ev.eventually (small h hg d.self_of_nhds.continuousAt),
    ev (Metric.isOpen_ball.mem_nhds half_center)] with w hw hs hd
  obtain ⟨ε,e⟩ := hw
  rw [← e] at hs
  rw [← e, M.diag_point h m hm ε hs]
  exact hp _ hd

end Model
end Mono

end OAI.NumberTheory.Transcendence.MixedTate.PathSpan
