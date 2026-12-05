module

public import OAI.Yamabe.Continuation.RegularLayers
import OAI.Yamabe.Degree.Linearization
import OAI.Yamabe.Continuation.OpenSurjectivity
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace OAI

/-!
# Finite forcing stages

Basic analytic facts about a good layer with forcing family.
-/

set_option autoImplicit false

public section

open Function
open scoped ContDiff

namespace Yamabe.Continuation.EquationLayer.RegularEquation

variable {I : Type} {l : EquationLayer I}
variable (h : l.RegularEquation) (s : ParameterStage I)
include h

theorem eval_smooth : ContDiff ℝ ∞ (uncurry (l.eval s)) := by
  have ht : ContDiff ℝ ∞ (fun z : s.parameters × l.X => (s.time z.1, z.2)) :=
    (s.time.contDiff.comp contDiff_fst).prodMk contDiff_snd
  apply ContDiff.add (h.smooth.comp ht)
  exact ContDiff.sum (fun i _ => ((s.weight i).contDiff.comp contDiff_fst).smul
    ((h.probe_smooth _).comp ht))

theorem eval_equivariant (p : s.parameters) : Degree.Equivariant l.a l.b (l.eval s p) := by
  intro g x
  simp only [eval, (h.fredholmEquation _).equiv g x, h.probe_equivariant _ _ g x, map_add, map_sum, map_smul]

theorem eval_fderiv (p : s.parameters) (x : l.X) :
    fderiv ℝ (l.eval s p) x = fderiv ℝ (l.f (s.time p)) x +
      ∑ i, s.weight i p • fderiv ℝ (l.probe (s.labels i) (s.time p)) x := by
  apply HasFDerivAt.fderiv
  have hp (i : I) : ContDiff ℝ ∞ (l.probe i (s.time p)) :=
    (h.probe_smooth i).comp (contDiff_const.prodMk contDiff_id)
  apply HasFDerivAt.fun_add ((h.fredholmEquation _).sm.differentiable (by simp) x).hasFDerivAt
  exact HasFDerivAt.fun_sum fun i _ =>
    ((hp _).differentiable (by simp) x).hasFDerivAt.const_smul (s.weight i p)

theorem eval_global (p : s.parameters) : Degree.FredholmEquation l.a l.b (l.eval s p) l.d := by
  apply (h.fredholmEquation (s.time p)).perturb (h.eval_equivariant s p)
  · exact (h.eval_smooth s).comp (contDiff_const.prodMk contDiff_id)
  · intro x
    rw [h.eval_fderiv, add_sub_cancel_left]
    exact (compactOperator (.id ℝ) l.X l.Y).sum_mem fun i _ =>
      (compactOperator (.id ℝ) l.X l.Y).smul_mem _ (h.probe_compact _ _ _)

theorem mem_U {q : l.Configuration} {x : l.X} (hx : l.a.orbitProjection x = q.val) : x ∈ l.U := by
  obtain ⟨y, hy, he⟩ := q.property
  obtain ⟨g, rfl⟩ := l.a.q_eq_q.mp (he.trans hx.symm)
  exact h.stable g hy

theorem solution_iff (p : s.parameters) {q : l.Configuration} {x : l.X}
    (hx : l.a.orbitProjection x = q.val) :
    l.Solution s p q ↔ l.eval s p x = 0 := by
  refine ⟨?_, fun hz => ⟨x, h.mem_U hx, hx, hz⟩⟩
  rintro ⟨y, _, he, hz⟩
  obtain ⟨g, rfl⟩ := l.a.q_eq_q.mp (he.trans hx.symm)
  rw [h.eval_equivariant, hz, map_zero]

/-- Pulling back a regularity test along any differentiable family suffices. -/
theorem surjective_eval_of_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E) (f : E → s.parameters × l.X) (hf : Differentiable ℝ f)
    (hd : Surjective (fderiv ℝ (uncurry (l.eval s) ∘ f) e)) :
    Surjective (fderiv ℝ (uncurry (l.eval s)) (f e)) := by
  rw [fderiv_comp _ ((h.eval_smooth s).differentiable (by simp) _) (hf _)] at hd
  exact .of_comp (g := fderiv ℝ f e) hd

theorem reg_iff (p : s.parameters) {q : l.Configuration} {x : l.X}
    (hx : l.a.orbitProjection x = q.val) :
    l.Regular s p q ↔ Surjective (fderiv ℝ (uncurry (l.eval s)) (p, x)) := by
  refine ⟨?_, fun hd => ⟨x, h.mem_U hx, hx, hd⟩⟩
  rintro ⟨y, _, he, hd⟩
  obtain ⟨g, rfl⟩ := l.a.q_eq_q.mp (he.trans hx.symm)
  let f (z : s.parameters × l.X) := (z.1, l.a.act g z.2)
  apply h.surjective_eval_of_comp s (p, y) f
  · exact differentiable_fst.prodMk
      (((l.a.lin g).differentiable.comp differentiable_snd).add_const (l.a.shift g))
  · have hf : uncurry (l.eval s) ∘ f = (l.b.lin g) ∘ uncurry (l.eval s) :=
      funext fun z => h.eval_equivariant s z.1 g z.2
    rw [hf, fderiv_comp _ (l.b.lin g).differentiableAt
      ((h.eval_smooth s).differentiable (by simp) _), (l.b.lin g).fderiv]
    exact (l.b.lin g).surjective.comp hd

theorem isOpen_surjective_eval :
    IsOpen {z | Surjective (fderiv ℝ (uncurry (l.eval s)) z)} :=
  isOpen_surjective.preimage ((h.eval_smooth s).continuous_fderiv (by simp))

theorem isOpen_reg : IsOpen {z : s.parameters × l.Configuration | l.Regular s z.1 z.2} := by
  have h₁ := (IsOpenMap.id.prodMap l.a.isOpenMap_q) _
    ((h.openU.preimage continuous_snd).inter (h.isOpen_surjective_eval s))
  refine Eq.mp (congrArg IsOpen (Set.ext ?_)) (h₁.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd) :
    Continuous (fun z : s.parameters × l.Configuration => (z.1, z.2.val))))
  rintro ⟨p, q⟩
  constructor
  · rintro ⟨⟨p', x⟩, ⟨hx, hd⟩, hxe⟩
    obtain ⟨rfl, he⟩ := Prod.mk.inj hxe
    exact ⟨x, hx, he, hd⟩
  · rintro ⟨x, hx, he, hd⟩
    exact ⟨(p, x), ⟨hx, hd⟩, Prod.ext rfl he⟩

theorem reg_extend {J : Type} [Fintype J] (j : J → I)
    {p : s.parameters} {q : l.Configuration} (hr : l.Regular s p q) :
    l.Regular (s.extend j) (p, 0) q := by
  obtain ⟨x, hx, he, hd⟩ := hr
  refine ⟨x, hx, he, ?_⟩
  let f (z : s.parameters × l.X) : (s.extend j).parameters × l.X := ((z.1, 0), z.2)
  apply h.surjective_eval_of_comp (s.extend j) (p, x) f
  · exact (differentiable_fst.prodMk (differentiable_const _)).prodMk differentiable_snd
  · have hf : uncurry (l.eval (s.extend j)) ∘ f = uncurry (l.eval s) :=
      funext fun z => congrFun (l.eval_extend_zero s j z.1) z.2
    rwa [hf]

end Yamabe.Continuation.EquationLayer.RegularEquation

end

end OAI
