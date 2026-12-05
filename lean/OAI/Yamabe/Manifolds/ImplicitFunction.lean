module
public import OAI.Yamabe.Manifolds.Space.Smoothness
public import OAI.Yamabe.NormedInstances.Basic
import OAI.Yamabe.Manifolds.Space.Local
import OAI.Yamabe.Manifolds.Parametric.HigherDerivatives
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting

namespace OAI

/-!
# Implicit and inverse function theorems with parameters

* Continuous parameters: `Implicit.implicit_cont`, `Implicit.inverse_cont`.
* Mixed smooth and continuous parameters: `Parametric.implicit`, `Parametric.inverse`.
* Manifolds parameters: `SmoothAt.implicit`, `SmoothAt.inverse`, `SmoothWithin.implicit`, `SmoothWithin.inverse`.
  The `_of_graph` variants show continuous solutions are smooth.
-/

section
open Set Function Filter Metric Topology
open scoped NNReal

namespace Yamabe.Manifolds.Implicit

variable {P E F : Type*} [TopologicalSpace P]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem fixed {p : P} {x : E} {T : P → E → E} {D : P → E → (E →L[ℝ] E)}
    (h : ∀ᶠ z in 𝓝 (p, x), ContinuousAt (uncurry T) z ∧
      HasFDerivAt (T z.1) (D z.1 z.2) z.2 ∧ ‖D z.1 z.2‖₊ ≤ 1 / 2)
    (hx : T p x = x) :
    ∃ g : P → E, g p = x ∧ (∀ᶠ q in 𝓝 p, ContinuousAt g q) ∧
      ∀ᶠ z in 𝓝 (p, x), T z.1 z.2 = z.2 ↔ g z.1 = z.2 := by
  obtain ⟨U, hU, V, hV, H⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨r, rp, hRV⟩ := nhds_basis_closedBall.mem_iff.mp hV
  let B := closedBall x r
  have hxB : x ∈ B := mem_closedBall_self rp.le
  have lip (q) (hq : q ∈ U) : LipschitzOnWith (1 / 2) (T q) B :=
    (convex_closedBall x r).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (f' := D q)
      (fun y hy => (H (mk_mem_prod hq (hRV hy))).2.1.hasFDerivWithinAt)
      (fun y hy => (H (mk_mem_prod hq (hRV hy))).2.2)
  have sol : ∀ᶠ q in 𝓝 p, ∃ y ∈ B, T q y = y := by
    have ht : Tendsto (fun q => T q x) (𝓝 p) (𝓝 x) := by
      conv_rhs => rw [← hx]
      exact h.self_of_nhds.1.tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)
    filter_upwards [hU, ht (closedBall_mem_nhds x (half_pos rp))] with q hq hsmall
    change dist (T q x) x ≤ r / 2 at hsmall
    have hmap : MapsTo (T q) B B := by
      intro y hy
      change dist (T q y) x ≤ r
      apply (dist_triangle _ (T q x) _).trans
      apply (add_le_add ((lip q hq).dist_le_mul y hy x hxB) hsmall).trans
      change dist y x ≤ r at hy
      push_cast
      linarith
    obtain ⟨y, hy, hty, -⟩ := ContractingWith.exists_fixedPoint' (K := 1 / 2)
      isClosed_closedBall.isComplete hmap
      ⟨by norm_num, fun a b => lip q hq a.prop b.prop⟩ hxB (edist_ne_top _ _)
    exact ⟨y, hy, hty⟩
  let g (q) := Classical.epsilon fun y => y ∈ B ∧ T q y = y
  have ok : ∀ᶠ q in 𝓝 p, q ∈ U ∧ g q ∈ B ∧ T q (g q) = g q ∧
      ∀ y ∈ B, dist (g q) y ≤ 2 * dist (T q y) y := by
    filter_upwards [hU, sol] with q hq sol
    obtain ⟨hg, eg⟩ : g q ∈ B ∧ T q (g q) = g q := Classical.epsilon_spec sol
    refine ⟨hq, hg, eg, fun y hy => ?_⟩
    have htri := dist_triangle (g q) (T q y) y
    have hl := (lip q hq).dist_le_mul _ hg _ hy
    rw [eg] at hl
    push_cast at hl
    linarith
  have iff : ∀ᶠ z in 𝓝 (p, x), T z.1 z.2 = z.2 ↔ g z.1 = z.2 := by
    filter_upwards [(continuous_fst.tendsto (p, x)).eventually ok,
      (continuous_snd.tendsto (p, x)) (closedBall_mem_nhds x rp)]
    rintro ⟨q, y⟩ ⟨-, -, eg, hl⟩ hy
    change T q y = y ↔ g q = y
    refine ⟨fun he => dist_le_zero.mp ?_, ?_⟩
    · apply (hl y hy).trans
      simp [he]
    · rintro rfl; exact eg
  refine ⟨g, iff.self_of_nhds.mp hx, ?_, iff⟩
  filter_upwards [ok.eventually_nhds] with q ok
  obtain ⟨hq, hg, eg, -⟩ := ok.self_of_nhds
  have ht : Tendsto (fun q' => T q' (g q)) (𝓝 q) (𝓝 (g q)) := by
    conv_rhs => rw [← eg]
    exact (H (mk_mem_prod hq (hRV hg))).1.tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [ok, Metric.tendsto_nhds.mp ht (ε / 2) (half_pos hε)] with q' ho hd
  apply (ho.2.2.2 (g q) hg).trans_lt
  change dist (T q' (g q)) (g q) < _ at hd
  linarith

/-- Given a continuous family of maps which are differentiable in the second variable,
at a zero where the derivative in the second variable is jointly continuous
and invertible we can locally solve for that variable continuously in the first. -/
public theorem implicit_cont {p : P} {x : E} {f : P × E → F} {D : P × E → (E →L[ℝ] F)}
    (h : ∀ᶠ z in 𝓝 (p, x), ContinuousAt f z ∧ HasFDerivAt (fun y => f (z.1, y)) (D z) z.2)
    (hc : ContinuousAt D (p, x)) (hi : (D (p, x)).IsInvertible) (hx : f (p, x) = 0) :
    ∃ g : P → E, g p = x ∧ (∀ᶠ q in 𝓝 p, ContinuousAt g q) ∧
      ∀ᶠ z in 𝓝 (p, x), f z = 0 ↔ g z.1 = z.2 := by
  obtain ⟨e, he⟩ := hi
  let T (q : P) (y : E) := y - e.symm (f (q, y))
  let D' (z : P × E) := ContinuousLinearMap.id ℝ E -
    (e.symm : F →L[ℝ] E).comp (D z)
  have dz : D' (p, x) = 0 := by
    ext v
    simp [D', ← he]
  have tc : ContinuousAt D' (p, x) :=
    continuousAt_const.sub (continuousAt_const.clm_comp hc)
  have hlt : ∀ᶠ z in 𝓝 (p, x), ‖D' z‖₊ < 1 / 2 :=
    tc.nnnorm.eventually (gt_mem_nhds (by norm_num [dz]))
  obtain ⟨g, hg, cg, eg⟩ := fixed (p := p) (x := x) (T := T)
    (D := fun q y => D' (q, y)) (by
      filter_upwards [h, hlt]
      rintro ⟨q, y⟩ ⟨cc, dd⟩ lt
      exact ⟨continuousAt_snd.sub (e.symm.continuous.continuousAt.comp cc),
        (hasFDerivAt_id _).sub (e.symm.hasFDerivAt.comp y dd), lt.le⟩) (by simp [T, hx])
  exact ⟨g, hg, cg, by simpa [T] using eg⟩

/-- Given a continuous family of maps which are differentiable in the second variable,
at a point where the derivative in the second variable is jointly continuous and
invertible we have a continuous family of local inverses. -/
public theorem inverse_cont {p : P} {x : E} {f : P × E → F} {D : P × E → (E →L[ℝ] F)}
    (h : ∀ᶠ z in 𝓝 (p, x), ContinuousAt f z ∧ HasFDerivAt (fun y => f (z.1, y)) (D z) z.2)
    (hc : ContinuousAt D (p, x)) (hi : (D (p, x)).IsInvertible) :
    ∃ g : P × F → E, g (p, f (p, x)) = x ∧ (∀ᶠ z in 𝓝 (p, f (p, x)), ContinuousAt g z) ∧
      (∀ᶠ z in 𝓝 (p, x), g (z.1, f z) = z.2) ∧
      ∀ᶠ z in 𝓝 (p, f (p, x)), f (z.1, g z) = z.2 := by
  let L (z : (P × F) × E) : P × E := (z.1.1, z.2)
  have cL : Continuous L := by fun_prop
  obtain ⟨g, hg, cg, eg⟩ := implicit_cont
    (p := (p, f (p, x))) (x := x) (f := fun z => f (L z) - z.1.2) (D := D ∘ L) (by
      filter_upwards [(cL.tendsto ((p, f (p, x)), x)).eventually h] with z hz
      exact ⟨(hz.1.comp cL.continuousAt).sub continuousAt_fst.snd, hz.2.sub_const _⟩)
    (hc.tendsto.comp (cL.tendsto _)) hi (sub_self _)
  refine ⟨g, hg, cg, ?_, ?_⟩
  · filter_upwards [(((continuous_fst.tendsto (p, x)).prodMk_nhds h.self_of_nhds.1).prodMk_nhds
      (continuous_snd.tendsto (p, x))).eventually eg] with z hz
    exact hz.mp (sub_self _)
  · nth_rw 2 [← hg] at eg
    filter_upwards [(tendsto_id.prodMk_nhds cg.self_of_nhds.tendsto).eventually eg] with z hz
    exact sub_eq_zero.mp (hz.mpr rfl)

end Yamabe.Manifolds.Implicit
end

section
open Set Filter Topology ContinuousLinearMap

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds

variable {P A E F : Type*} [TopologicalSpace P]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : P} {a : A} {x : E} {n : ℕ∞}

namespace Implicit

/-- Derivative formula for a continuous implicit solution. -/
public theorem hasFDerivAt_graph {f : A × E → F} {g : A → E}
    {D : A × E →L[ℝ] F} (hf : HasFDerivAt f D (a, g a))
    (hi : (D ∘L inr ℝ A E).IsInvertible)
    (hg : ContinuousAt g a) (he : ∀ᶠ b in 𝓝 a, f (b, g b) = 0) :
    HasFDerivAt g (- ((D ∘L inr ℝ A E).inverse ∘L (D ∘L inl ℝ A E))) a := by
  let B := D ∘L inr ℝ A E
  let M := (fst ℝ A F).prod (B.inverse ∘L (snd ℝ A F - (D ∘L inl ℝ A E) ∘L fst ℝ A F))
  have h := HasFDerivAt.of_comp_of_leftInverse (continuousAt_id.prodMk hg)
    (hasFDerivAt_fst.prodMk hf) (hasFDerivAt_prodMk_left a 0)
    (he.mono fun _ h => Prod.ext rfl h) (f'symm := M) (by
      rintro ⟨u, v⟩
      refine Prod.ext rfl ?_
      change B.inverse (D (u, v) - D (u, 0)) = v
      rw [← map_sub, Prod.mk_sub_mk, sub_self, sub_zero]
      exact hi.inverse_apply_self v)
  convert h.snd using 1
  ext u
  change -B.inverse (D (u, 0)) = B.inverse (0 - D (u, 0))
  rw [zero_sub, map_neg]

variable {f : P → A × E → F}

private theorem derivPC (h : Parametric n f p (a, x)) (hn : 1 ≤ n) :
    HasFDerivAt (f p) (fderiv ℝ (f p) (a, x)) (a, x) :=
  (h.contDiffAt.differentiableAt (by exact_mod_cast (zero_lt_one.trans_le hn).ne')).hasFDerivAt

private noncomputable def verticalDerivative (f : P → A × E → F) (q : P) (b : A) (y : E) :=
  fderiv ℝ (f q) (b, y) ∘L inr ℝ A E

private theorem hasFDerivAt_vertical (h : Parametric n f p (a, x)) (hn : 1 ≤ n) :
    HasFDerivAt (fun y => f p (a, y)) (verticalDerivative f p a x) x :=
  (derivPC h hn).comp x (hasFDerivAt_prodMk_right _ _)

private theorem contVert (h : Parametric n f p (a, x)) (hn : 1 ≤ n) :
    ContinuousAt (fun z : P × A × E => verticalDerivative f z.1 z.2.1 z.2.2) (p, a, x) :=
  (h.fderiv (k := 0) (by simpa using hn)).continuousAt.clm_comp continuousAt_const

variable [CompleteSpace E]

private noncomputable def rule (D : A × E →L[ℝ] F) :=
  - ((D ∘L inr ℝ A E).inverse ∘L (D ∘L inl ℝ A E))

private theorem pcRule {D : A × E →L[ℝ] F} (k : ℕ)
    (hi : (D ∘L inr ℝ A E).IsInvertible) :
    Parametric k (fun _ => rule) p D := by
  have cd : ContDiffAt ℝ (k : ℕ∞) rule D :=
    ((hi.contDiffAt_map_inverse.comp D
       (contDiffAt_id.clm_comp contDiffAt_const)).clm_comp
       (contDiffAt_id.clm_comp contDiffAt_const)).neg
  exact Parametric.of_contDiffNear (cd.eventually (by simp))

private theorem pcGraph {g : P × A → E} (hn : 1 ≤ n)
    (h : ∀ᶠ z in 𝓝 (p, a), Parametric n f z.1 (z.2, g z) ∧
        (verticalDerivative f z.1 z.2 (g z)).IsInvertible ∧ ContinuousAt g z ∧ f z.1 (z.2, g z) = 0) :
    Parametric n (fun q b => g (q, b)) p a := by
  apply Parametric.of_eventually_nat
  filter_upwards [h.eventually_nhds]
  rintro ⟨q, b⟩ hz k hk
  induction k with
  | zero =>
    rw [Nat.cast_zero, parametric_zero_iff]
    exact hz.mono fun _ ht => ht.2.2.1
  | succ k ih =>
    rw [Nat.cast_succ] at hk ⊢
    obtain ⟨hb, hi, -, -⟩ := hz.self_of_nhds
    have ch := Parametric.id.prodMk (ih ((le_self_add).trans hk))
    have chD := (hb.fderiv hk).comp (f := fun q b => (b, g (q, b))) (x := b) ch
    have chR := Parametric.comp (g := fun _ => rule) (hf := chD) (by exact pcRule k hi)
    apply Parametric.of_succ chR
    filter_upwards [hz.eventually_nhds]
    rintro ⟨r, c⟩ hy
    obtain ⟨hc, hi, cg, -⟩ := hy.self_of_nhds
    exact ⟨hasFDerivAt_graph (derivPC hc hn) hi
      (cg.comp (continuousAt_const.prodMk continuousAt_id))
      ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (hy.mono fun _ ht => ht.2.2.2)), cg⟩

end Implicit
open Implicit

variable [CompleteSpace E]

/-- Invertibility of the vertical derivative persists on a neighborhood. -/
public theorem Parametric.eventually_isInvertible_right {f : P → A × E → F}
    (h : Parametric n f p (a, x)) (hn : 1 ≤ n)
    (hi : (fderiv ℝ (fun y => f p (a, y)) x).IsInvertible) :
    ∀ᶠ z in 𝓝 (p, a, x), (fderiv ℝ (fun y => f z.1 (z.2.1, y)) z.2.2).IsInvertible := by
  rw [(hasFDerivAt_vertical h hn).fderiv] at hi
  filter_upwards [h.eventually, contVert h hn (ContinuousLinearEquiv.isOpen.mem_nhds hi)]
  rintro ⟨q, b, y⟩ hc hi'
  rw [(hasFDerivAt_vertical hc hn).fderiv]
  exact hi'

/-- Implicit function theorem with parameters for `Parametric`. -/
public theorem Parametric.implicit {f : P → A × E → F} (h : Parametric n f p (a, x)) (hn : 1 ≤ n)
    (hi : (fderiv ℝ (fun y => f p (a, y)) x).IsInvertible) (hz : f p (a, x) = 0) :
    ∃ g : P → A → E, g p a = x ∧ Parametric n g p a ∧
      ∀ᶠ z in 𝓝 (p, a, x), f z.1 z.2 = 0 ↔ g z.1 z.2.1 = z.2.2 := by
  let r := ((Homeomorph.prodAssoc P A E).continuous.tendsto ((p, a), x))
  rw [(hasFDerivAt_vertical h hn).fderiv] at hi
  obtain ⟨g, rfl, cg, eq⟩ := implicit_cont
    (p := (p, a)) (x := x) (f := fun z => f z.1.1 (z.1.2, z.2))
    (D := fun z => verticalDerivative f z.1.1 z.1.2 z.2) (by
      filter_upwards [r.eventually h.eventually]
      rintro ⟨⟨q, b⟩, y⟩ hc
      exact ⟨hc.continuousAt.tendsto.comp
        ((Homeomorph.prodAssoc P A E).continuous.tendsto ((q, b), y)), hasFDerivAt_vertical hc hn⟩)
    ((contVert h hn).tendsto.comp r) hi hz
  have last := ((Homeomorph.prodAssoc P A E).symm.continuous.tendsto (p, a, g (p, a))).eventually eq
  refine ⟨fun q b => g (q, b), rfl, pcGraph (f := f) hn ?_, last⟩
  have t := tendsto_id.prodMk_nhds cg.self_of_nhds.tendsto
  filter_upwards [(r.comp t).eventually h.eventually, cg, t.eventually eq,
    (r.comp t) (contVert h hn (ContinuousLinearEquiv.isOpen.mem_nhds hi))]
    with z hc cg eq hi
  exact ⟨hc, hi, cg, eq.mpr rfl⟩

/-- Inverse function theorem with parameters for `Parametric`. -/
public theorem Parametric.inverse {f : P → E → F} (h : Parametric n f p x) (hn : 1 ≤ n)
    (hi : (fderiv ℝ (f p) x).IsInvertible) :
    ∃ g : P → F → E, g p (f p x) = x ∧ Parametric n g p (f p x) ∧
      (∀ᶠ z in 𝓝 (p, x), g z.1 (f z.1 z.2) = z.2) ∧
      ∀ᶠ z in 𝓝 (p, f p x), f z.1 (g z.1 z.2) = z.2 := by
  have pc : Parametric n (fun q z => f q z.2 - z.1) p (f p x, x) := by
    simp_rw [sub_eq_add_neg]
    exact Parametric.add (Parametric.comp (g := f) (by exact h) (Parametric.of_contDiff contDiff_snd))
      (Parametric.of_contDiff contDiff_fst.neg)
  obtain ⟨g, e, hg, eg⟩ := pc.implicit hn
    (by simpa only [fderiv_sub_const] using hi) (sub_self _)
  refine ⟨g, e, hg, ?_, ?_⟩
  · filter_upwards [((continuous_fst.tendsto (p, x)).prodMk_nhds
      (h.continuousAt.prodMk continuousAt_snd)).eventually eg] with z hz
    exact hz.mp (sub_self _)
  · nth_rw 2 [← e] at eg
    filter_upwards [((continuous_fst.tendsto (p, f p x)).prodMk_nhds
      (continuousAt_snd.prodMk hg.continuousAt)).eventually eg] with z hz
    exact sub_eq_zero.mp (hz.mpr rfl)

end Yamabe.Manifolds
end

section
open Set Filter Topology
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds

open Space

variable {X E F : Type*} [TopologicalSpace X] [Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : X × E → F} {n : ℕ∞} {s : Set X} {p : X} {x : E}

namespace Implicit

private theorem branch {k : ℕ}
    (h : Fits k f (s ×ˢ univ) (p, x)) (hk : (1 : ℕ∞) ≤ k) (hp : p ∈ s)
    (hi : (fderiv ℝ (fun y => f (p, y)) x).IsInvertible) (hz : f (p, x) = 0) :
    ∃ g : X → E, g p = x ∧ Fits k g s p ∧
      (∀ᶠ z in 𝓝[s ×ˢ univ] (p, x), f z = 0 ↔ g z.1 = z.2) ∧
      ∀ᶠ z in 𝓝[s ×ˢ univ] (p, x), (fderiv ℝ (fun y => f (z.1, y)) z.2).IsInvertible := by
  obtain ⟨φ₀, pc₀, eq⟩ := h.chart k le_rfl
  let φ (i : parameters X) (y : ambient X × E) : F := φ₀ (i, (0 : E)) y
  have pc : Parametric k φ (parameter p) (embedding p p, x) :=
    pc₀.reparam (φ := fun i => (i, (0 : E)))
      (Eventually.of_forall fun _ => continuousAt_id.prodMk continuousAt_const)
  change ∀ᶠ z in _, φ (parameter z.1) (embedding p z.1, z.2) = f z at eq
  have hp' := mk_mem_prod hp (mem_univ x)
  have deq : ∀ᶠ z in 𝓝[s ×ˢ univ] (p, x),
      fderiv ℝ (fun y => φ (parameter z.1) (embedding p z.1, y)) z.2 =
      fderiv ℝ (fun y => f (z.1, y)) z.2 := by
    filter_upwards [eventually_eventually_nhdsWithin.mpr eq, self_mem_nhdsWithin]
    rintro ⟨q, y⟩ eq hq
    have t : Tendsto (Prod.mk q) (𝓝 y) (𝓝[s ×ˢ univ] (q, y)) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds tendsto_id,
        Eventually.of_forall fun _ => ⟨hq.1, trivial⟩⟩
    exact EventuallyEq.fderiv_eq (t.eventually eq)
  rw [← deq.self_of_nhdsWithin hp'] at hi
  obtain ⟨G, hG, pcG, eqG⟩ := pc.implicit hk hi ((eq.self_of_nhdsWithin hp').trans hz)
  have t : Tendsto (fun z => (parameter z.1, embedding p z.1, z.2))
      (𝓝[s ×ˢ univ] (p, x)) (𝓝 (parameter p, embedding p p, x)) :=
    (((continuous_parameter.tendsto p).comp (continuous_fst.tendsto (p, x))).prodMk_nhds
      (((continuousAt_embedding p).tendsto.comp (continuous_fst.tendsto (p, x))).prodMk_nhds
        (continuous_snd.tendsto _))).mono_left nhdsWithin_le_nhds
  refine ⟨fun q => G (parameter q) (embedding p q), hG, ?_, ?_, ?_⟩
  · exact ⟨(pcG.continuousAt.tendsto.comp ((continuous_parameter.tendsto p).prodMk_nhds
        (continuousAt_embedding p))).mono_left nhdsWithin_le_nhds,
      ⟨fun _ => (0 : E), Eventually.of_forall fun _ => continuousAt_const,
        Eventually.of_forall fun _ => rfl⟩,
      fun _ hl => ⟨G, pcG.mono hl, Eventually.of_forall fun _ => rfl⟩⟩
  · filter_upwards [eq, t.eventually eqG] with z eq e
    rw [← eq]; exact e
  · filter_upwards [deq, t.eventually (pc.eventually_isInvertible_right hk hi)] with z eq i
    rw [← eq]; exact i

omit [Space X] [NormedSpace ℝ E] [CompleteSpace E] in
private theorem tendsto_graph {g : X → E} (cg : ContinuousWithinAt g s p) :
    Tendsto (fun q => (q, g q)) (𝓝[s] p) (𝓝[s ×ˢ univ] (p, g p)) :=
  (continuousWithinAt_id.prodMk cg).tendsto_nhdsWithin (fun _ h => ⟨h, trivial⟩)

end Implicit
open Implicit

/-- Implicit function theorem with parameters within a set. -/
public theorem SmoothWithin.implicit (h : SmoothWithin n f (s ×ˢ univ) (p, x)) (hp : p ∈ s)
    (hn : 1 ≤ n)
    (hi : (fderiv ℝ (fun y => f (p, y)) x).IsInvertible) (hz : f (p, x) = 0) :
    ∃ g : X → E, g p = x ∧ SmoothWithin n g s p ∧
      ∀ᶠ z in 𝓝[s ×ˢ univ] (p, x), f z = 0 ↔ g z.1 = z.2 := by
  obtain ⟨g, rfl, f1, eq, inv⟩ := branch (k := 1) (h.fits.of_le (by simpa using hn)) (by simp) hp hi hz
  refine ⟨g, rfl, (smoothWithin_iff_of_mem hp).mpr ?_, eq⟩
  have t := tendsto_graph f1.continuous
  filter_upwards [t.eventually h.eventually, self_mem_nhdsWithin, t.eventually inv,
    t.eventually (eventually_eventually_nhdsWithin.mpr eq), t.eventually eq]
    with q h hq i eq z
  rw [fits_iff_forall_nat]
  intro k hk
  have hk' : (↑(max k 1) : ℕ∞) ≤ n := by exact_mod_cast max_le hk hn
  obtain ⟨g', eg, hg, eq', -⟩ := branch (h.fits.of_le hk')
    (by exact_mod_cast le_max_right k 1) hq i (z.mpr rfl)
  refine ((hg.congr_of_eventuallyEq ?_ eg.symm).of_le (Nat.cast_le.mpr (le_max_left _ _)))
  have t' := tendsto_graph hg.continuous
  rw [eg] at t'
  filter_upwards [t'.eventually eq, t'.eventually eq'] with _ eq eq'
  exact eq.mp (eq'.mpr rfl)

public theorem SmoothWithin.implicit_of_graph {g : X → E} (h : SmoothWithin n f (s ×ˢ univ) (p, g p))
    (hp : p ∈ s) (hn : 1 ≤ n) (hi : (fderiv ℝ (fun y => f (p, y)) (g p)).IsInvertible)
    (cg : ContinuousWithinAt g s p) (hz : ∀ᶠ q in 𝓝[s] p, f (q, g q) = 0) :
    SmoothWithin n g s p := by
  obtain ⟨g', e, hg', eq⟩ := h.implicit hp hn hi (hz.self_of_nhdsWithin hp)
  refine hg'.congr_of_eventuallyEq ?_ e.symm
  filter_upwards [(tendsto_graph cg).eventually eq, hz] with _ eq z
  exact (eq.mp z).symm

public theorem SmoothAt.implicit (h : SmoothAt n f (p, x)) (hn : 1 ≤ n)
    (hi : (fderiv ℝ (fun y => f (p, y)) x).IsInvertible) (hz : f (p, x) = 0) :
    ∃ g : X → E, g p = x ∧ SmoothAt n g p ∧
      ∀ᶠ z in 𝓝 (p, x), f z = 0 ↔ g z.1 = z.2 := by
  simpa using h.smoothWithin.implicit (mem_univ _) hn hi hz

public theorem SmoothAt.implicit_of_graph {g : X → E} (h : SmoothAt n f (p, g p)) (hn : 1 ≤ n)
    (hi : (fderiv ℝ (fun y => f (p, y)) (g p)).IsInvertible)
    (cg : ContinuousAt g p) (hz : ∀ᶠ q in 𝓝 p, f (q, g q) = 0) :
    SmoothAt n g p :=
  h.smoothWithin.implicit_of_graph (mem_univ _) hn hi cg.continuousWithinAt (by simpa)

-- Technical precomposition + target shift. Local helper to keep dependencies small.
omit [CompleteSpace E] in
private theorem inverseAux (h : SmoothWithin n f (s ×ˢ univ) (p, x)) (hp : p ∈ s) (b : F) :
    SmoothWithin n (fun z : (X × F) × E => f (z.1.1, z.2) - z.1.2)
      ((s ×ˢ univ) ×ˢ univ) ((p, b), x) := by
  let r (z : (X × F) × E) := (z.1.1, z.2)
  have t (z) : Tendsto r (𝓝[(s ×ˢ univ) ×ˢ univ] z) (𝓝[s ×ˢ univ] (r z)) :=
    (continuous_fst.fst.prodMk continuous_snd).continuousAt.continuousWithinAt.tendsto_nhdsWithin
      (fun _ h => ⟨h.1.1, trivial⟩)
  refine (smoothWithin_iff_of_mem (mk_mem_prod (mk_mem_prod hp (mem_univ b)) (mem_univ x))).mpr ?_
  filter_upwards [(t ((p, b), x)).eventually h.eventually]
  rintro ⟨⟨q, c⟩, y⟩ h
  refine ⟨Tendsto.sub (h.continuousWithinAt.tendsto.comp (t _))
      continuous_fst.snd.continuousAt.continuousWithinAt,
    ⟨fun _ => (0 : F), Eventually.of_forall fun _ => continuousAt_const,
      Eventually.of_forall fun _ => rfl⟩, ?_⟩
  intro k hk
  obtain ⟨g, hg, eq⟩ := h.fits.chart k hk
  let G (i : (parameters X × F) × E) (w : (ambient X × F) × E) : F :=
    g (i.1.1, i.2) (w.1.1, w.2) + -w.1.2
  have pc : Parametric k G ((parameter q, 0), 0) ((embedding q q, c), y) := by
    refine Parametric.add ?_ (Parametric.of_contDiff contDiff_fst.snd.neg)
    refine Parametric.comp (g := fun i : (parameters X × F) × E => g (i.1.1, i.2)) ?_
      (Parametric.of_contDiff (contDiff_fst.fst.prodMk contDiff_snd))
    exact Parametric.reparam (φ := fun i : (parameters X × F) × E => (i.1.1, i.2)) (by exact hg)
      (Eventually.of_forall fun _ => continuousAt_fst.fst.prodMk continuousAt_snd)
  refine ⟨G, pc, ?_⟩
  filter_upwards [(t ((q, c), y)).eventually eq] with z eq
  change (_ : F) + -z.1.2 = _ - _
  exact (congrArg (fun u : F => u + -z.1.2) eq).trans (sub_eq_add_neg _ _).symm

/-- Inverse function theorem with parameters within a set. -/
public theorem SmoothWithin.inverse (h : SmoothWithin n f (s ×ˢ univ) (p, x)) (hp : p ∈ s)
    (hn : 1 ≤ n)
    (hi : (fderiv ℝ (fun y => f (p, y)) x).IsInvertible) :
    ∃ g : X × F → E, g (p, f (p, x)) = x ∧ SmoothWithin n g (s ×ˢ univ) (p, f (p, x)) ∧
      (∀ᶠ z in 𝓝[s ×ˢ univ] (p, x), g (z.1, f z) = z.2) ∧
      ∀ᶠ z in 𝓝[s ×ˢ univ] (p, f (p, x)), f (z.1, g z) = z.2 := by
  obtain ⟨g, e, hg, eq⟩ := (inverseAux h hp (f (p, x))).implicit ⟨hp, trivial⟩ hn
    (by simpa only [fderiv_sub_const] using hi) (sub_self _)
  refine ⟨g, e, hg, ?_, ?_⟩
  · have t := ((continuousAt_fst.continuousWithinAt.prodMk h.continuousWithinAt).prodMk
      continuousAt_snd.continuousWithinAt).tendsto_nhdsWithin
        (t := (s ×ˢ univ) ×ˢ univ) (fun _ h => ⟨⟨h.1, trivial⟩, trivial⟩)
    filter_upwards [t.eventually eq] with z h
    exact h.mp (sub_self _)
  · have t := tendsto_graph hg.continuousWithinAt
    rw [e] at t
    filter_upwards [t.eventually eq] with z h
    exact sub_eq_zero.mp (h.mpr rfl)

public theorem SmoothWithin.inverse_of_graph {g : X × F → E} {b : F}
    (h : SmoothWithin n f (s ×ˢ univ) (p, g (p, b))) (hp : p ∈ s) (hn : 1 ≤ n)
    (hi : (fderiv ℝ (fun y => f (p, y)) (g (p, b))).IsInvertible)
    (cg : ContinuousWithinAt g (s ×ˢ univ) (p, b))
    (hz : ∀ᶠ z in 𝓝[s ×ˢ univ] (p, b), f (z.1, g z) = z.2) :
    SmoothWithin n g (s ×ˢ univ) (p, b) :=
  (inverseAux h hp b).implicit_of_graph ⟨hp, trivial⟩ hn
    (by simpa only [fderiv_sub_const] using hi) cg
    (hz.mono fun _ h => sub_eq_zero.mpr h)

public theorem SmoothAt.inverse (h : SmoothAt n f (p, x)) (hn : 1 ≤ n)
    (hi : (fderiv ℝ (fun y => f (p, y)) x).IsInvertible) :
    ∃ g : X × F → E, g (p, f (p, x)) = x ∧ SmoothAt n g (p, f (p, x)) ∧
      (∀ᶠ z in 𝓝 (p, x), g (z.1, f z) = z.2) ∧
      ∀ᶠ z in 𝓝 (p, f (p, x)), f (z.1, g z) = z.2 := by
  simpa using h.smoothWithin.inverse (mem_univ _) hn hi

public theorem SmoothAt.inverse_of_graph {g : X × F → E} {b : F}
    (h : SmoothAt n f (p, g (p, b))) (hn : 1 ≤ n)
    (hi : (fderiv ℝ (fun y => f (p, y)) (g (p, b))).IsInvertible)
    (cg : ContinuousAt g (p, b))
    (hz : ∀ᶠ z in 𝓝 (p, b), f (z.1, g z) = z.2) :
    SmoothAt n g (p, b) := by
  simpa using h.smoothWithin.inverse_of_graph (mem_univ _) hn hi cg.continuousWithinAt (by simpa)

end Yamabe.Manifolds
end

end OAI
