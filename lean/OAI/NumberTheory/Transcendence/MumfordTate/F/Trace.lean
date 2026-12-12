module

public import OAI.NumberTheory.Transcendence.MumfordTate.F.Class
public import OAI.NumberTheory.Transcendence.MumfordTate.F.Conclusion
import OAI.NumberTheory.Transcendence.MumfordTate.F.Pairing
import OAI.NumberTheory.Transcendence.MumfordTate.F.Projected
import OAI.NumberTheory.Transcendence.Groups.RSys.HomGroup
import OAI.NumberTheory.Transcendence.Groups.RationalPoint
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Trace conclusion from class result
-/

namespace OAI.NumberTheory.Transcendence.MumfordTate.F

open Groups RSys Matrix Set Filter

variable {n : Type} [DecidableEq n] [Fintype n]

public lemma orbit_trace {G : Subgroup (GL n ℂ)} {s : Set (GL n ℂ)}
    (hs : s ⊆ G) (h : RationalOrbit G s)
    {C : Matrix n n ℂ} (hQ : IsRationalPoint ℚ C)
    (hC : ∀ g ∈ G, Commute g.val C) :
    ∃ r : ℚ, ∀ g ∈ G, ssPart g ∈ s → (g.val * C).trace = r := by
  obtain ⟨x, hx, _⟩ := h.algebraic
  have he {y} (hy : y ∈ s) : (y.val * C).trace = (x.val * C).trace := by
    obtain ⟨k, hk, _, rfl⟩ := h.conjugate ℂ hx hy
      (isRationalPoint_complex _) (isRationalPoint_complex _)
    exact Separation.trace_mul_conj _ _ _ (hC _ hk)
  have hd : DefinedOver ℚ s := by
    rw [← h.equations, locus_eq]
    exact definedOver_zClosureOver
  have hr : IsRationalPoint ℚ (x.val * C).trace := by
    intro τ hτ
    rw [ClassTest.twist_trace, twist_matrix_mul, hQ _ hτ]
    exact he (hd _ hτ hx)
  obtain ⟨r, hr⟩ := isRationalPoint_iff.mp hr
  refine ⟨r, fun g hg hsg => ?_⟩
  rw [← Separation.trace_mul_of_ssPart g C (hC _ hg) (hC _ (hs hsg)),
    he hsg, ← hr, eq_ratCast]

public lemma traceConclusion {K : IntermediateField ℚ ℂ} {φ : Phi} {X : Sys K n}
    (h : X.FrobeniusClasses φ) :
    TraceConclusion X φ := by
  have hf := mem_cofinite.mp h.classes
  refine ⟨hf.toFinset, fun C hQ hC =>
    ⟨(isHom_self_iff_group.mpr ⟨hQ, hC⟩).rat_dR, fun p hp ι => ?_⟩⟩
  rw [hf.mem_toFinset, mem_compl_iff, mem_ofPred_eq, not_not] at hp
  obtain ⟨s, hs, horb, hpb⟩ := (hp ι).1
  obtain ⟨r, hr⟩ := orbit_trace hs horb hQ (fun g hg => (hC g hg).symm)
  refine ⟨r, fun κ hκ => ?_⟩
  obtain ⟨het, hcr⟩ := hpb κ hκ
  constructor
  · rw [trace_mul_comm, ← trace_crBetti_mul]
    obtain ⟨hm, hss⟩ := hcr X.P
      (by rw [locus_eq]; exact subset_zClosureOver (mem_singleton _))
    exact hr _ hm hss
  intro ℓ hℓ σ hσ
  rw [trace_mul_comm]
  exact hr _ (X.rho_mem_group ℓ σ) (het ℓ hℓ σ hσ)

public theorem traceTheoremFor {geo : GeoPred} {φ : Phi} (h : FrobeniusClassesAll geo φ) :
    TraceTheoremFor geo φ := by
  intro _ _ _ _ _ X hx
  exact traceConclusion (h X hx)

end OAI.NumberTheory.Transcendence.MumfordTate.F
