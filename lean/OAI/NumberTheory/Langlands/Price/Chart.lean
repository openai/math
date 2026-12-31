module

public import OAI.NumberTheory.Langlands.Price.Deformation.DeformationAPI
import OAI.NumberTheory.Langlands.Price.Comparison

/-!
# Deformation charts

Continuity of the deformation from the unit ball.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open Filter Topology

variable {C : TriCat.{0}} {P Q : Price C} {W V : C → ℂ}
  {ι : Type*} {l : Filter ι} {w v : ι → C → ℂ}

/-- Convergence in mass operator norm of bounded functions. -/
structure OpLimit (P : Price C) (l : Filter ι) (w : ι → C → ℂ) (W : C → ℂ) : Prop where
  bound : ∃ K : ℝ, 0 < K ∧ ∀ X, ‖W X‖ ≤ K * P.mass X
  limit ⦃ε : ℝ⦄ : 0 < ε → ∀ᶠ i in l, ∀ X, ‖w i X - W X‖ ≤ ε * P.mass X

namespace OpLimit

lemma transfer (h : P.OpLimit l w W) {K : ℝ} (k : 0 < K)
    (m : ∀ X, P.mass X ≤ K * Q.mass X) : Q.OpLimit l w W where
  bound := by
    obtain ⟨b,b0,u⟩ := h.bound
    refine ⟨b*K, by positivity, fun X => (u X).trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (m _) b0.le
  limit := by
    intro ε hε
    filter_upwards [h.limit (div_pos hε k)] with i hi X
    exact (hi X).trans ((mul_le_mul_of_nonneg_left (m X) (div_nonneg hε.le k.le)).trans_eq
      (by rw [← mul_assoc, div_mul_cancel₀ _ k.ne']))

lemma close (h : P.OpLimit l w W) {d} (e : Q.Close P d) : Q.OpLimit l w W :=
  h.transfer (Real.exp_pos d) e.mass

lemma const (l : Filter ι) {K} (k : 0 < K) (h : ∀ X, ‖W X‖ ≤ K * P.mass X) :
    P.OpLimit l (fun _ => W) W :=
  ⟨⟨_,k,h⟩,fun _ e => Eventually.of_forall fun _ X =>
    by simpa using mul_nonneg e.le (P.mass_nonneg X)⟩

lemma congr (h : P.OpLimit l w W) (e : ∀ᶠ i in l, ∀ X, w i X = v i X)
    (e' : ∀ X, W X = V X) : P.OpLimit l v V := by
  rw [← funext e']
  refine ⟨h.bound,?_⟩
  intro ε hε
  filter_upwards [h.limit hε,e] with i hi u X
  rw [← u]
  exact hi _

lemma charge {p : ι → Price C} (t : Tendsto p l (𝓝 P)) :
    P.OpLimit l (fun i => (p i).Z) P.Z :=
  ⟨⟨1,one_pos,by simpa using P.norm_Z_le_mass⟩,
    fun _ e => t.eventually (eventually_error _ e)⟩

lemma add (h : P.OpLimit l w W) (j : P.OpLimit l v V) :
    P.OpLimit l (fun i X => w i X + v i X) (fun X => W X + V X) where
  bound := by
    obtain ⟨a,a0,A⟩ := h.bound
    obtain ⟨b,b0,B⟩ := j.bound
    refine ⟨a+b,by positivity,fun X => ?_⟩
    rw [add_mul]
    exact (norm_add_le ..).trans (add_le_add (A X) (B X))
  limit := by
    intro ε e
    filter_upwards [h.limit (half_pos e),j.limit (half_pos e)] with i u t X
    rw [add_sub_add_comm]
    exact (norm_add_le ..).trans ((add_le_add (u X) (t X)).trans_eq (by ring))

lemma mul (h : P.OpLimit l w W) {a : ι → ℂ} {b : ℂ} (t : Tendsto a l (𝓝 b)) :
    P.OpLimit l (fun i X => a i * w i X) (fun X => b * W X) := by
  obtain ⟨K,k,u⟩ := h.bound
  have p : 0 < ‖b‖+1 := by positivity
  constructor
  · refine ⟨(‖b‖+1)*K, by positivity, fun X => ?_⟩
    rw [norm_mul,mul_assoc]
    exact mul_le_mul (by linarith) (u X) (norm_nonneg _) p.le
  · intro ε e
    filter_upwards [h.limit (div_pos (half_pos e) p),
      t.norm.eventually (gt_mem_nhds (by linarith : ‖b‖ < ‖b‖+1)),
      Metric.tendsto_nhds.mp t _ (div_pos (half_pos e) k)] with i y ai d X
    rw [dist_eq_norm] at d
    rw [show a i * w i X - b * W X = a i * (w i X - W X) + (a i - b) * W X by ring]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,norm_mul]
    refine (add_le_add (mul_le_mul ai.le (y X) (norm_nonneg _) p.le)
      (mul_le_mul d.le (u X) (norm_nonneg _) (by positivity))).trans_eq ?_
    rw [← mul_assoc, mul_div_cancel₀ _ p.ne', ← mul_assoc (ε/2/K), div_mul_cancel₀ _ k.ne']
    ring

open scoped ComplexConjugate in
lemma conjugate (h : P.OpLimit l w W) :
    P.OpLimit l (fun i X => conj (w i X)) (fun X => conj (W X)) := by
  constructor
  · simpa using h.bound
  · intro ε e
    filter_upwards [h.limit e] with i hi X
    rw [← map_sub, RCLike.norm_conj]
    exact hi X

end OpLimit

/-- Chart with whole open charge ball. -/
structure Chart (P : Price C) (W : C → ℂ) : Prop where
  complete : P.Complete
  charge : IsCharge W
  error : ∃ ε : ℝ, 0 ≤ ε ∧ ε < 1 ∧ P.Error W ε

/-- Result of deformation; unspecified off the ball. -/
def deform (P : Price C) (W : C → ℂ) : Price C :=
  open Classical in
  if h : ∃ Q : Price C, Q.Complete ∧ Q.Z = W ∧ P.Disp Q (1/2)
    then h.choose else P

lemma Complete.deform (h : P.Complete) (W) : (P.deform W).Complete := by
  unfold Price.deform
  split
  · rename_i H
    exact H.choose_spec.1
  · exact h

namespace Chart

variable [Deformation]

private lemma spec (s : P.Chart W) :
    (P.deform W).Z = W ∧ P.Disp (P.deform W) (1/2) := by
  unfold Price.deform
  split
  · rename_i H
    exact H.choose_spec.2
  · rename_i n
    obtain ⟨ε,hε,lt,e⟩ := s.error
    obtain ⟨Q,c,z,d⟩ := Deformation.exists_price _ _ _ s.complete s.charge hε lt e
    exact (n ⟨Q,c,z,d.mono (arc_lt lt).le⟩).elim

lemma deform_charge (s : P.Chart W) : (P.deform W).Z = W := s.spec.1

lemma disp (s : P.Chart W) : P.Disp (P.deform W) (1/2) := s.spec.2

lemma exists_disp (s : P.Chart W) : ∃ d < (1:ℝ)/2, P.Disp (P.deform W) d := by
  obtain ⟨ε,hε,lt,e⟩ := s.error
  rw [← s.deform_charge] at e
  exact ⟨_,arc_lt lt,s.disp.improve_arc e hε lt (by linarith [arc_lt lt])⟩

lemma unique (s : P.Chart W) (z : Q.Z = W) (d : P.Disp Q (1/2)) :
    P.deform W = Q :=
  (s.disp.symm.trans d).eq (by norm_num) (s.deform_charge.trans z.symm)

lemma tendsto {p : ι → Price C} (s : P.Chart W)
    (hs : ∀ᶠ i in l, (p i).Chart (w i))
    (t : Tendsto p l (𝓝 P)) (k : P.OpLimit l w W) :
    Tendsto (fun i => (p i).deform (w i)) l (𝓝 (P.deform W)) := by
  obtain ⟨d,dlt,dp⟩ := s.exists_disp
  have b := half_pos (sub_pos.mpr dlt)
  apply tendsto_of_error (d := d + (1/2-d)/2 + 1/2) (by linarith)
  · filter_upwards [hs,tendsto_iff.mp t _ b] with i h e
    exact (dp.symm.trans e.disp).trans h.disp
  intro δ g
  obtain ⟨ε,hε,lt,e⟩ := s.error
  rw [← s.deform_charge] at e
  have m := Deformation.mass_lower hε (dp.mono (by linarith)) e
  filter_upwards [hs,k.limit (mul_pos g (sub_pos.mpr lt))] with i h u X
  rw [h.deform_charge,s.deform_charge]
  exact (u X).trans ((mul_assoc ..).le.trans (mul_le_mul_of_nonneg_left (m X) g.le))

end Chart

end OAI.NumberTheory.Langlands.Price
