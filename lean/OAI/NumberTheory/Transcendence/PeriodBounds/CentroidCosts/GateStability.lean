module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.ConeRobustness
import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.Sparse
import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.GateCriteria
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.WireEstimates

/-!
# Robustness: Arch gate existence and agreement

For the tangent action. Uses motion perturbation lemma.
The tight bounds follow as in Schanuel.Presentation.Perturbation
(inverse estimate by absorption, here around any unitary).
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison
open Filter Matrix Real OAI.NumberTheory.Transcendence.Schanuel Circuit
open scoped Matrix.Norms.L2Operator

variable {F : ThermalInput} {A : Safe F.C.mood} {u v : ∀ i, Matrix (A i) (A i) ℂ} {c : ℝ}

private lemma two {a : ℝ} (p : 0 < a) :
    ∀ᶠ i in F.b.U, 2 ≤ exp (a / F.b.t i) := by
  filter_upwards [F.b.t_zero.eventually (ge_mem_nhds p)] with i hi
  linarith [add_one_le_exp (a / F.b.t i), (one_le_div (F.b.t_pos i)).mpr hi]

private lemma bounds (g : Twist A A) (h : Perturb F A g.mat v c) :
    AdmissibleGate.Tight F.C.mood g.mat ∧ AdmissibleGate.Tight F.C.mood g.back := by
  have b : ∀ᶠ i in F.b.U, ‖g.mat i‖ ≤ 2 ∧ ‖g.back i‖ ≤ 2 := by
    filter_upwards [h.small, two (F := F) h.pos] with i hi ei
    have k : v i ∈ unitary _ := ⟨h.unit i, mul_eq_one_comm.mp (h.unit i)⟩
    have d : ‖g.mat i - v i‖ ≤ 2⁻¹ := by
      rw [neg_div, exp_neg] at hi; exact hi.trans (by gcongr)
    constructor
    · linarith [norm_sub_norm_le (g.mat i) (v i), CStarRing.norm_of_mem_unitary k]
    · have : ‖v i * g.back i‖ - ‖g.mat i * g.back i‖ ≤ 2⁻¹ * ‖g.back i‖ := by
        refine (norm_sub_norm_le ..).trans ?_
        rw [norm_sub_rev, ← sub_mul]
        refine (norm_mul_le ..).trans ?_
        gcongr
      rw [g.forward, norm_one, CStarRing.norm_mem_unitary_mul _ k] at this
      linarith
  constructor <;> intro a p <;>
    filter_upwards [b, two (F := F) p] with i hi ei
  · exact ValuationType.on_arch.mpr (hi.1.trans ei)
  · exact ValuationType.on_arch.mpr (hi.2.trans ei)

private lemma self_perturb (k : ∀ i, star (v i) * v i = 1) :
    Perturb F A v v 1 :=
  ⟨one_pos, .of_forall fun i => by rw [sub_self, norm_zero]; positivity, k⟩

private lemma liftPerturb {g : ∀ i, GL (A i) ℂ}
    (h : Perturb F A (fun i => (g i).val) v c) :
    ∃ k : A ⇝ A, ∀ i, k.mat i = (g i).val := by
  let t : Twist A A :=
    ⟨_, _, fun i => (g i).val_inv, fun i => (g i).inv_val, .top, .top⟩
  obtain ⟨a,b⟩ := bounds t h
  exact ⟨⟨_,_,.tight t.forward t.backward a b, t.field, t.field'⟩,fun _ => rfl⟩

private lemma fix [Hot] (t : Twist A A) (h : Perturb F A t.mat v c) :
    t.move F.C (zeroPt F.C A) = zeroPt F.C A := by
  obtain ⟨a,b⟩ := bounds t h
  exact t.fixes_tight F.C a b

public theorem Primed.of_prerequisites [OperatorBounds] : Primed where
  hatch h := ⟨liftPerturb h, liftPerturb (self_perturb h.unit)⟩
  fixes k _ := Zone.ext (fix _ (self_perturb k))
  strip {F A u v c} h {_ x r} hr hx := by
    apply Zone.ext
    refine u.twist.agree_strip v.twist (fix _ (self_perturb h.unit))
      (by rw [fix u.twist h, ShiftedLattice.IsOrigin.vol_origin]) ?_ hx
    refine .of_on ?_
    filter_upwards [h.small] with i hi
    have ht := F.b.t_pos i
    exact ValuationType.on_arch.mpr (hi.trans (by gcongr))

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison
