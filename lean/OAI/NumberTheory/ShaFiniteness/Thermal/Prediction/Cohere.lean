module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Budget.Limit
public import OAI.NumberTheory.ShaFiniteness.Thermal.Shear.Compare
public import OAI.NumberTheory.ShaFiniteness.Thermal.Path.Box

/-!
## Coherence across scales

Train a track at each scale by sampling exact minimum routes.
Shear all of them (fixed loom, independent of scale), telescope once,
then unshear paying just two interleaving errors.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal.Frame
open OAI.NumberTheory.HeckeWeil.AR Real Filter MeasureTheory
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}
  (r : Frame D) (n : ℕ)

lemma Q_out {X} (bx : Boxed p X) {c} (hc : 0 < c) {z} (hz : z ∉ strip p) :
    r.Q n c 1 z (X z) = 0 := by
  rcases outside hz with h|h
  · rw [bx.lo h, r.Q_low n hc (by linarith [M_pos p])]
  · rw [bx.hi h, r.Q_high n _ (by linarith [M_pos p])]

/-- Trained at the k-th scale. -/
def model (k : ℕ) := train p (r.route_anti n (scale_pos k))

lemma model_box (k) : Boxed p (r.model n k) := train_box ..

lemma model_in (k) {z} (hz : z ∈ strip p) :
    r.Q n (scale k) 1 z (r.model n k z) ≤ r.q n (scale k) z + 4 * δ p := by
  rw [model, train_in _ _ hz]
  apply (r.Q_lip n _ _ _ (snap p z * δ p) _).trans
  rw [← q_route]
  have h := r.q_lip n (scale_pos k) (snap p z * δ p) z
  rw [abs_sub_comm] at h
  linarith [snap_err p z]

lemma model_loss {k} (hk : k ≤ steps p) :
    r.loss n (r.model n k) (scale k) 1 ≤ 1/p.P^800 := by
  have hc := scale_pos k
  have iq : IntegrableOn (r.q n (scale k)) (strip p) :=
    (r.q_cont n hc).continuousOn.integrableOn_compact isCompact_Icc
  have ic : IntegrableOn (fun _ => 4 * δ p) (strip p) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  rw [loss, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _ => r.Q_out n (r.model_box n k) hc)]
  apply (setIntegral_mono_on
    ((r.Q_sorts n hc one_pos).integrable _).integrableOn
    (iq.add ic) measurableSet_Icc (fun _ hz => r.model_in n k hz)).trans
  rw [integral_add' iq ic, strip_const]
  change r.bill n _ + _ ≤ _
  refine (add_le_add_left (r.bill_small n ⟨k,Nat.lt_succ_of_le hk⟩) _).trans ?_
  money

def sheared (k) := r.shear n (r.model n k)

lemma link {k} (hk : k+1 ≤ steps p) :
    error (r.ν none) (r.sheared n k) (r.sheared n (k+1)) ≤ 1/p.P^390 := by
  have ht : 0 < 1/p.P^400 := by money
  refine (r.adjacent n _ _ (scale_pos (k+1)) ht).trans ?_
  rw [scale_succ]
  apply (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (r.model_loss n (Nat.le_of_succ_le hk)) zero_le_two)
    (r.model_loss n hk)) (by positivity)) _).trans
  money

lemma walk_links {k} (hk : k ≤ steps p) :
    error (r.ν none) (r.sheared n 0) (r.sheared n k) ≤ k * (1/p.P^390) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_one_mul]
    exact (error_triangle ..).trans (add_le_add (ih (Nat.le_of_succ_le hk)) (r.link n hk))

/-- The common predictor. -/
abbrev predictor := r.model n (steps p)

lemma cohere :
    error (r.ν none) (r.model n 0) (r.predictor n) ≤ 1/p.P^76 := by
  have tri := (error_triangle ..).trans (add_le_add (r.shear_error n (r.model n 0))
    ((error_triangle ..).trans (add_le_add (r.walk_links n le_rfl)
      ((error_symm ..).trans_le (r.shear_error n (r.predictor n))))))
  exact tri.trans (by money)

end OAI.NumberTheory.ShaFiniteness.Thermal.Frame
