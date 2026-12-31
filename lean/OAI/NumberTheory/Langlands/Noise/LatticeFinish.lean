module

public import OAI.NumberTheory.Langlands.Noise.Cloud
import OAI.NumberTheory.Langlands.Noise.Lattice.Endpoint
import OAI.NumberTheory.Langlands.FinLaw.Pi

/-!
# Comparing noise across gates; lattice conclusion

Given a move, track the new noise at an input stable for chart labels. Its
active coordinate is accurate up to bounded error; its inactive cost changes
by very little. For noise of substantial weight the new lift stays inside the
truncation, and its energy increases negligibly. The total variation estimate
now follows by using the direction with larger source partition function.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Noise.Lattice

open ArithmeticGeometry.Langlands

open NumberField Module

variable {E K : Type} [Field E] [NumberField E]
    [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

open Real (exp)
open Cloud

variable {S : Setup E K} {k D n : ℕ}

open Probability.Langlands.Cov
open scoped _root_.Matrix _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {ι κ : Type} [Fintype ι] [Fintype κ]

local notation "A" => Word K k

namespace Chart

open FinLaw

variable {p : Params S k D n} (c : Chart p)

local notation "N" => (Fintype.card ι : ℝ)

def exception : Set (ι → A) := {x | ∃ i, x i ∈ c.bad}

lemma prob_exception : (unif (ι → A)).prob c.exception ≤ N * (p.B^4)⁻¹ := by
  classical
  have h : (unif A).prob c.bad ≤ (p.B^4)⁻¹ := by
    rw [prob_unif, Nat.card_coe_set_eq, div_le_iff₀ (by exact_mod_cast Nat.card_pos)]
    exact c.bad_le
  let f := c.bad.indicator (fun _ ↦ (1 : ℝ))
  have nn : ∀ x, 0 ≤ f x := Set.indicator_nonneg (fun _ _ ↦ zero_le_one)
  calc
    _ ≤ (unif (ι → A)).expect (fun x ↦ ∑ i, f (x i)) := by
      rw [prob_eq_expect]
      apply expect_mono
      intro x _
      split
      · rename_i hx
        obtain ⟨i, hi⟩ := hx
        have hle := Finset.single_le_sum (fun j _ ↦ nn (x j)) (Finset.mem_univ i)
        simpa [f, hi] using hle
      · exact Finset.sum_nonneg fun _ _ ↦ nn _
    _ ≤ ∑ _i : ι, (p.B^4)⁻¹ := by
      rw [unif_pi, expect_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [expect_eval_pi]
      exact h
    _ = _ := by simp

open EN Lab

variable [DecidableEq ι]
    {l : ι → ℕ} {Q : Point ι} {t : ℝ}
    {F : Frame ι} {e : Gate (stack ι (Word K k)) (stack ι (Word K k))}

local notation "M" => Matrix ι ι ℂ

lemma size (hι : Fintype.card ι ≤ n) (hm : c.cloud.Move l F e) :
    ‖(F : M)‖ ≤ p.B^3 := by
  obtain ⟨f, hf, _⟩ := hm
  refine (matrix_le p.bp.le (fun i j ↦ (c.sim_tip (hf i j)).le)).trans ?_
  growth [p.dim hι, p.h.b]

/-- Track through the whole gate, retaining the cost of the original
inactive coordinate. -/
lemma track (hm : c.cloud.Move l F e) {x : ι → A} (hx : x ∉ c.exception)
    {z y} (hy : p.Lift l z y) (h : p.energy l Q t y ≤ p.B) (j) :
    Track S (D ^ l j) (e (x+z) j - e x j) (((F : M) *ᵥ (S.act ∘ y)) j)
      (N * (2*p.B)) (‖S.off (y j)‖ + N * (p.width (l j) / p.B^30)) := by
  obtain ⟨f, hf, he⟩ := hm
  have step (i) := (c.sim_tip (hf j i)).track (x := x i) (fun h ↦ hx ⟨i,h⟩)
    (hy.box i) (hy.mem i) (p.inactive h i)
  have sum := Track.sum step Finset.univ
  simp only [hy.red, Finset.card_univ] at sum
  have id : Track S (D ^ l j) (z j) (S.act (y j)) 0 ‖S.off (y j)‖ :=
    ⟨_, hy.red _, hy.mem _, by simp, le_rfl⟩
  refine (id.add sum).congr ?_ ?_ (by simp) le_rfl
  · rw [he, he, Finset.sum_sub_distrib]
    simp only [Pi.add_apply]
    abel
  · change S.act (y j) + ((((F : M)-1) *ᵥ (S.act ∘ y)) j) = _
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Function.comp_apply]
    abel

omit [DecidableEq ι] in
lemma off_bound (hι : Fintype.card ι ≤ n)
    {j : ℕ} (hj : Level k j) {u v : S.ring}
    (hu : ‖S.off u‖ ≤ p.B * p.width j)
    (hv : ‖S.off v‖ ≤ ‖S.off u‖ + N * (p.width j / p.B^30)) :
    ‖S.off v‖ ≤ p.U ∧ p.cost j v ≤ p.cost j u + (p.B^10)⁻¹ := by
  constructor
  · refine hv.trans ((add_le_add hu le_rfl).trans (le_trans ?_ (p.width_hi hj)))
    growth [p.dim hι, p.h.b, p.width_pos j]
  · unfold Params.cost
    refine (div_le_div_of_nonneg_right hv (p.width_pos j).le).trans ?_
    rw [add_div]
    refine add_le_add le_rfl ?_
    growth [p.dim hι, p.h.b, p.width_pos j]

lemma active_bound (hι : Fintype.card ι ≤ n)
    (ht : t ∈ Set.Icc (left k) (right K k)) (hQ : SmallPt (p.B^10) Q)
    {x y} (hx : penalty Q t x ≤ p.B)
    (hy : ∀ j, ‖y j - x j‖ ≤ N * (2*p.B)) :
    (∀ j, ‖y j‖ ≤ p.R) ∧ penalty Q t y ≤ penalty Q t x + (p.B^10)⁻¹ := by
  have lo : p.B^100 ≤ Real.exp t :=
    p.h.left_min.trans (Real.exp_le_exp.mpr ((sub_le_self _ (by unfold stretch; positivity)).trans
      ht.1))
  have hi : p.B^40 * Real.exp t ≤ p.R :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht.2) (pow_nonneg p.bp.le _)).trans
      p.h.max_act
  have he : ∀ j, ‖y j - x j‖ ≤ Real.exp t / p.B^40 :=
    fun j ↦ (hy j).trans (by growth [lo, p.h.b, p.dim hι])
  refine ⟨fun j ↦ ?_, p.error hι hQ hx he⟩
  refine (norm_le_norm_sub_add ..).trans ((add_le_add (he j) (p.active hι hQ hx j)).trans
    (le_trans ?_ hi))
  growth [p.h.b]

lemma weight (hι : Fintype.card ι ≤ n) (hl : ∀ i, Level k (l i))
    (ht : t ∈ Set.Icc (left k) (right K k))
    (hm : c.cloud.Move l F e) (hFQ : SmallPt (p.B^10) (F • Q))
    (x) (hx : x ∉ c.exception) (z) (hz : Real.exp (-p.B) < (p.weight l Q t).val z) :
    (1 - (p.B^4)⁻¹) * (p.weight l Q t).val z ≤
      (p.weight l (F • Q) t).val ((e (x+z) : ι → A) - e x) := by
  obtain ⟨y, hy, h⟩ := p.typical l Q t hz
  choose v red mem act off using c.track hm hx hy h
  have hp : penalty (F • Q) t ((F : M) *ᵥ (S.act ∘ y)) ≤ p.B := by
    rw [penalty_smul]
    exact p.pen h
  obtain ⟨ha, hp'⟩ := active_bound hι ht hFQ hp (y := S.act ∘ v) act
  rw [penalty_smul] at hp'
  have ho (j) := off_bound hι (hl j) (p.inactive h j) (off j)
  have hv : p.Lift l ((e (x+z) : ι → A) - e x) v :=
    ⟨fun j ↦ p.box_one (S.lat_mono (p.dvd (hl j)) (mem j)) (ha j) (ho j).1, red, mem⟩
  rw [p.weight_lift _ _ _ hy, p.weight_lift _ _ _ hv]
  have hd : p.energy l (F • Q) t v ≤ p.energy l Q t y + (p.B^4)⁻¹ := by
    unfold Params.energy
    refine (add_le_add hp' (Finset.sum_le_sum fun j _ ↦ (ho j).2)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_add_add_comm]
    refine add_le_add le_rfl ?_
    growth [p.dim hι, p.h.b]
  have he : 1 - (p.B^4)⁻¹ ≤ Real.exp (-(p.B^4)⁻¹) := by
    rw [sub_eq_add_neg, add_comm]
    exact Real.add_one_le_exp _
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans ?_
  rw [mul_comm, ← Real.exp_add, ← neg_add]
  exact Real.exp_le_exp.mpr (neg_le_neg hd)

lemma compare (hι : Fintype.card ι ≤ n) (hl : ∀ i, Level k (l i))
    (ht : t ∈ Set.Icc (left k) (right K k))
    (hm : c.cloud.Move l F e) (hFQ : SmallPt (p.B^10) (F • Q))
    (hn : (p.weight l (F • Q) t).total ≤ (p.weight l Q t).total) :
    ((c.cloud.channel l Q t).relabel e.toEquiv e.toEquiv).tv (c.cloud.channel l (F • Q) t)
      ≤ haze k := by
  have b := p.bp
  refine ((p.weight l Q t).compare _ (e.toEquiv : (ι → A) ≃ (ι → A)) c.exception hn
    (inv_nonneg.mpr (pow_nonneg b.le 4)) (Real.exp_pos _).le
    (c.weight hι hl ht hm hFQ)).trans ?_
  refine (add_le_add (add_le_add le_rfl (p.total_tail hι)) c.prob_exception).trans ?_
  apply le_trans _ p.h.haze_le
  growth [p.h.b, p.dim hι]

lemma tv (hι : Fintype.card ι ≤ n) (hl : ∀ i, Level k (l i))
    (hQ : SmallPt (reach k) Q) (ht : t ∈ Set.Icc (left k) (right K k))
    (hm : c.cloud.Move l F e) (hm' : c.cloud.Move l F⁻¹ e.symm) :
    ((c.cloud.channel l Q t).relabel e.toEquiv e.toEquiv).tv (c.cloud.channel l (F • Q) t)
      ≤ haze k := by
  have hF : Short (p.B^3) F := ⟨c.size hι hm, c.size hι hm'⟩
  have hFQ : SmallPt (p.B^10) (F • Q) :=
    ((hQ.mono p.h.reach_le).smul hF).mono (by growth [p.h.b])
  rcases le_total (p.weight l (F • Q) t).total (p.weight l Q t).total with hn | hn
  · exact c.compare hι hl ht hm hFQ hn
  rw [tv_flip]
  have g := c.compare (Q := F • Q) hι hl ht hm'
  rw [inv_smul_smul] at g
  exact g (p.small hQ) hn

omit [Fintype ι] [DecidableEq ι] in
lemma conditions : c.cloud.Conditions n where
  toIdentities := c.identities
  clean := c.clean
  concentrated hι _ hl _ hQ _ ht := p.concentrated hι hl hQ ht
  diffuse hι _ _ _ hQ _ ht := p.diffuse hι _ hQ ht
  tv hι _ hl _ hQ _ ht := c.tv hι hl hQ ht

end Chart
end OAI.NumberTheory.Langlands.Noise.Lattice

namespace OAI.NumberTheory.Langlands.Noise

public theorem clouds : Clouds := by
  intro E K _ _ _ _ _ S n
  filter_upwards [Lattice.parameters S n] with k hk D hD
  obtain ⟨p⟩ := hk D hD
  obtain ⟨c⟩ := p.chart
  exact ⟨_, c.conditions⟩

end OAI.NumberTheory.Langlands.Noise
