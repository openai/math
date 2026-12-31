module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature.Certificate
public import Mathlib.Topology.Instances.Matrix

/-!
# Taking the certificate to the limit

Readings and tables may change; projection is compact. Use
just closed conditions on projections.
-/

@[expose] public section

noncomputable section

open Function Matrix
open scoped BigOperators ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature


variable {n : ℕ} {I : Type} [Fintype I]

open Filter Topology Real
open Finset

private def box (s : Probe I n) : Set (Slab n) :=
  {P | ∀ j k, P j k ∈ Metric.closedBall 0 √(s.q)}

private theorem compact (s : Probe I n) : IsCompact (box s) :=
  isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_closedBall _ _

private theorem bound {s : Probe I n} {W P : Slab n} (v : s.Valid W P) :
    P ∈ box s := by
  have id : (s.q:ℝ) = ∑ j, ∑ k, ‖P j k‖^2 := by
    simp_rw [← gram_diag]
    rw [gram,v.herm,v.idem,← v.trace,tr, trace, Complex.re_sum]
    rfl
  intro j k
  rw [Metric.mem_closedBall,dist_zero_right,id]
  apply le_sqrt_of_sq_le
  refine le_trans (b := ∑ k, ‖P j k‖^2) ?_ ?_
  · exact single_le_sum (f := fun k => ‖P j k‖^2) (fun _ _ => sq_nonneg _) (mem_univ k)
  exact single_le_sum (f := fun j => ∑ k, ‖P j k‖^2)
    (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)) (mem_univ j)

variable {s : Probe I n} {p : Panel n}

private theorem continuous_factor {X : Type} [TopologicalSpace X] {f : X → Slab n}
    (cf : Continuous f) (j) : Continuous (fun x => factor (f x) j) := by
  unfold factor
  refine Continuous.inv₀ ?_ (fun _ => (gram_pos _ _).ne')
  unfold gram
  fun_prop

attribute [local fun_prop] continuous_factor


private theorem closed_valid (s : Probe I n) :
    IsClosed {x : Slab n × Slab n | s.Valid x.1 x.2} := by
  have iff (W P) :
      s.Valid W P ↔
        Pᴴ = P ∧ P*P=P ∧ tr P = s.q ∧
          ∀ x, euclid x ∈ s.relations → P * (Wᴴ * x) = Wᴴ * x :=
    ⟨fun h => ⟨h.herm,h.idem,h.trace,h.holds⟩, fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩
  simp only [iff,Set.ofPred_and,Set.ofPred_forall]
  refine IsClosed.inter (isClosed_eq (by fun_prop) continuous_snd) ?_
  refine IsClosed.inter (isClosed_eq (by fun_prop) continuous_snd) ?_
  refine IsClosed.inter (isClosed_eq (by unfold tr; fun_prop) continuous_const) ?_
  refine isClosed_iInter fun x => isClosed_iInter fun _ => ?_
  exact isClosed_eq (by fun_prop) (by fun_prop)

private theorem closed (s : Probe I n) (p : Panel n) :
    IsClosed {x : Slab n × Slab n | Certificate s p x.1 x.2} := by
  have load : Continuous (fun x : Slab n × Slab n => loadSq p x.1) := by
    unfold loadSq Panel.miss gram
    fun_prop
  have budget : Continuous (fun x : Slab n × Slab n => allowance p x.1 x.2) := by
    unfold allowance
    fun_prop
  simp only [Certificate,Set.ofPred_and]
  refine (closed_valid s).inter ((isClosed_le continuous_const load).inter ?_)
  exact isClosed_le continuous_const
    (budget.add ((load.sub continuous_const).sqrt.mul continuous_const))


theorem passage (tested : Tested s p) {W} (low : Lower W) (unit : IsUnit W) :
    ∃ P, Certificate s p W P := by
  have : FirstCountableTopology (Slab n) :=
    inferInstanceAs (FirstCountableTopology (Fin n → Fin n → ℂ))
  obtain ⟨A,hA,lim⟩ := mem_closure_iff_seq_limit.mp (tested W low unit)
  have cert (i) : Certificate s p (A i) (s.projection (A i)) := by
    obtain ⟨_,inv,_,fits,read⟩ := hA i
    exact Table.certificate (s.valid inv) fits read
  obtain ⟨P,_,f,mono,t⟩ := (compact s).tendsto_subseq (fun i => bound (cert i).1)
  exact ⟨P, (closed s p).mem_of_tendsto ((lim.comp mono.tendsto_atTop).prodMk_nhds t)
    (Eventually.of_forall (fun i => cert (f i)))⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature
