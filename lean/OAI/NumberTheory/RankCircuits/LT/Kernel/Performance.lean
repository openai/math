module

public import OAI.NumberTheory.RankCircuits.LT.Kernel.Ensemble

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open XL.Auto GL2 Filter Topology MeasureTheory

variable {K : Type} [Field K] [NumberField K] {s : ℝ}

local notation "G" => GL2 (Ade K)

open scoped InnerProductSpace
attribute [local instance] room_light room_open
variable [Fact (0 < s)]
variable {A T D : Amp (GL2 (Ade K))}

private lemma series {I : Type} [Countable I] (f : I → G → ℂ)
    {g : G → ℂ} {a : I → ℂ} (c : ∀ i, Continuous (f i))
    (b : ∃ M : ℝ, ∀ L : Finset I, ∀ x, ‖∑ i ∈ L, f i x‖ ≤ M)
    (h : ∀ x, HasSum (fun i => f i x) (g x))
    (term : ∀ i, (∫ x, f i x ∂room K s) = a i) :
    HasSum a (∫ x, g x ∂room K s) := by
  obtain ⟨M,m⟩ := b
  have integrable i : Integrable (f i) (room K s) :=
    (integrable_const M).mono' (c i).aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa using m {i} x)
  have t : Tendsto (fun L : Finset I => ∫ x, ∑ i ∈ L, f i x ∂room K s)
      atTop (𝓝 (∫ x, g x ∂room K s)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => M)
      (Eventually.of_forall fun _ =>
        (continuous_finsetSum _ (fun i _ => c i)).aestronglyMeasurable)
      (Eventually.of_forall fun L => Eventually.of_forall (m L))
      (integrable_const M) (Eventually.of_forall h)
  simp_rw [integral_finsetSum _ (fun i _ => integrable i), term] at t
  exact t

namespace Ensemble

variable {S : Set (Amp (GL2 (Ade K)))} {m : ℕ} (e : Ensemble s D S m)

def factor (σ : G → G) (i : e.I) : ℂ :=
  ∫ x, star ((e.v i).val (σ x)) * (e.v i).val x ∂room K s

variable {σ : GL2 (Ade K) → GL2 (Ade K)}

lemma fixed {i} (h : ∀ x, (e.v i).val (σ x) = (e.v i).val x) :
    e.factor σ i = 1 := by
  simp_rw [factor, h, ← mic_inner]
  exact e.unit i

include e in
lemma soft2 : Soft s (D^(2*m)) := by
  rw [two_mul,pow_add]
  exact e.soft.left _

lemma plays (t : Spin s σ) {b : e.I → ℂ}
    (h : ∀ i, A.act (e.v i).val = b i • (e.v i).val) :
    HasSum (fun i => e.factor σ i * e.t i ^ (2*m) * b i)
      (response s σ (D^(2*m)) A) := by
  have := e.countable
  let l := e.soft.left A
  rw [response_eq t e.soft2 A]
  apply series (fun i x =>
    ⟪l.tap x, mic (e.v i)⟫_ℂ * ⟪mic (e.v i), e.soft.tap (σ x)⟫_ℂ)
  · intro i
    exact (l.tap_cont.inner continuous_const).mul
      (continuous_const.inner (e.soft.tap_cont.comp t.cont))
  · obtain ⟨M,hM⟩ := l.tap_sq
    obtain ⟨N,hN⟩ := e.soft.tap_sq
    exact ⟨M+N,fun L x =>
      (listen_bound e.orth _ _ L).trans (add_le_add (hM _) (hN _))⟩
  · intro x
    have eqn := l.tap_pair e.soft x (σ x)
    rw [star_pow,e.selfadj,mul_assoc,← pow_add,← two_mul] at eqn
    rw [← eqn]
    exact listen_sum e.orth _ _ (e.full _)
  · intro i
    have eig := (sound_eigen_iff A (e.v i) (b i)).mpr (h i)
    rw [factor, ← integral_mul_const, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    have right :
        ⟪mic (e.v i), e.soft.tap (σ x)⟫_ℂ =
          star ((sound s (D^m) (e.v i)).val (σ x)) := by
      rw [← e.soft.tap_test, ← inner_conj_symm]
      rfl
    rw [right,l.tap_test,map_mul,Module.End.mul_apply,e.power,map_smul,eig]
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
    rw [star_mul, star_pow,e.real,two_mul,pow_add]
    ring

end Ensemble

end OAI.NumberTheory.RankCircuits.LT.Kernel
