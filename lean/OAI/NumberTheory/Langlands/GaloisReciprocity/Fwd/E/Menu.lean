module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Healthy
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Macro
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.PriceAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Bargain
import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.SplitOff.ProfileSplit
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid.PivotTag
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid.Gas
import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Ask
import OAI.NumberTheory.Langlands.FlagOps
import OAI.Probability.Langlands.Cov.Invariance

/-! Low sheet bargains. Macro water estimates. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Probability.Langlands

open Physics Pitch _root_.Filter
open scoped _root_.Topology

variable {P : Seed} {I : Type} {U : UFrame I}

variable {n : ℕ}

namespace Station.State

variable {e : Station P} (y : e.State)

/-- Low sheet on the indicated wires and rows; pair it with the plain cold tag. -/
def hot {r} (j : Fin r ↪ Fin n) (w : Fin r → P.ι → e.W) :=
  y.kit.sheet .low w j

def cold {r} (j : Fin r ↪ Fin n) :=
  e.c.tag ((bank e.W j).trans (.right y.A _)) (-temp e.W)

lemma cold_eq {r} (j : Fin r ↪ Fin n) :
    y.cold j = e.g.S.run (plug y.A (bank e.W j)) (e.c.tag (.right _ _) (-temp e.W)) := by
  rw [← Climate.tag_trans]
  rfl

variable (h : e.Healthy)
include h

lemma opposed {r} (j : Fin r ↪ Fin n) (w) :
    y.hot j w + y.cold j = 0 := by
  rw [hot, Instrument.sheet, y.cold_eq, ← Rack.run_add]
  have l := h.valid.stack_add_opposite y.p .low w
  dsimp only [pole] at l
  rw [l, Rack.run_zero]

omit h in
lemma as_tag {r} (j : Fin r ↪ Fin n) (w) :
    ∃ p : Port (GroupLab e.W (Fin r)) _, y.hot j w = e.c.tag p (temp e.W) := by
  rw [hot, Instrument.sheet, stack, ← Climate.tag_trans]
  exact ⟨_, rfl⟩

lemma hot_norm {r} (j : Fin r ↪ Fin n) (w) :
    dist (y.hot j w) 0 = √r := by
  obtain ⟨p,g⟩ := y.as_tag j w
  rw [g]
  have := h.nt
  simpa using tag_group_norm p h.valid 1

lemma cold_norm {r} (j : Fin r ↪ Fin n) :
    dist (y.cold j) 0 = √r := by
  have := h.nt
  unfold cold
  simpa using tag_group_norm ((bank e.W j).trans (.right y.A _)) h.valid (-1)

variable [PriceAPI] {κ : Type} [Fintype κ] (T : Stage e.g.S κ y.A)

lemma identity_bound (s : T.Sound) {r} (j : Fin r ↪ Fin n) (w : κ → Fin r → P.ι → e.W) :
    T.cost (y.water n 1) (fun i => y.hot j (w i)) +
      T.cost (y.water n 1) (fun _ => y.cold j) ≤
      ∑ k, ask e.c y.p .low T (e.scalar (wireLevel n (j k)) 0) (fun i => w i k) := by
  have := h.nt
  let x := e.palette.profile e.c.G (wireLevel n ∘ j) 1
  have a := SplitOff.profile_diag h.noise.toExact h.physical (wireLevel n) j 0
  rw [show (0 : Fin n → ℝ) ∘ ⇑j = 0 from rfl, Cov.diag_zero, Cov.diag_zero] at a
  have b : SplitOff (bank e.W j) x (y.kit.pool (wireLevel n) 1 1) :=
    a.trans (.left ..)
  rw [y.cold_eq]
  refine (Bargain.stack_cost h.valid T s y.p b w).le.trans
    (Bargain.stack_le h.valid T s y.p ?_ w)
  intro k
  have c := SplitOff.profile_axis h.noise.toExact h.physical (wireLevel n ∘ j) 0 k
  rwa [Cov.diag_zero] at c

lemma bound (s : T.Sound) {r} (j : Fin r ↪ Fin n) (Q)
    (w : κ → Fin r → P.ι → e.W) :
    T.cost (y.water n Q) (fun i => y.hot j (w i)) +
      T.cost (y.water n Q) (fun _ => y.cold j) ≤
      (∑ k, ask e.c y.p .low T (e.scalar (wireLevel n (j k)) 0) (fun i => w i k)) +
        2 * (dist (y.water n Q) (y.water n 1) * √r) := by
  refine (add_le_add (Bargain.continuity T s (y.water n 1) _ (Real.sqrt_nonneg _)
    (fun i => (y.hot_norm h ..).le)) (Bargain.continuity T s (y.water n 1) _
      (Real.sqrt_nonneg _) (fun _ => (y.cold_norm h j).le))).trans ?_
  rw [add_add_add_comm, ← two_mul]
  exact add_le_add (y.identity_bound h T s j w) le_rfl

end Station.State

namespace Station.Healthy

variable {e : Station P} (h : e.Healthy) (y : e.State)
include h

open EN

lemma water_norm (n) (Q) : dist (y.water n Q) 0 ≤ 2 * (e.M ^ 101 * √n) := by
  let x := e.palette.profile e.c.G (wireLevel n)
  change dist (e.showGas (x Q ⊗ₑ x 1)) _ ≤ _
  rw [Station.showGas, h.valid.dist_gas_zero]
  have g := dist_tens_le (x Q) (x 1) 0 0
  rw [zero_tens_zero] at g
  refine (mul_le_mul_of_nonneg_left g (temp_nonneg e.W)).trans ?_
  rw [mul_add, ← h.valid.dist_gas_zero, ← h.valid.dist_gas_zero, two_mul]
  apply add_le_add
  · simpa using! h.gas_profile (wireLevel n) Q
  · simpa using! h.gas_profile (wireLevel n) 1

lemma water_shift (noise : e.palette.Good n) (loss : Noise.loss e.k ≤ 1)
    {Q R : Cov.Point (Fin n)} (hQ : Noise.Fits e.k Q) (hR : Noise.Fits e.k R) :
    dist (y.water n Q) (y.water n R) ≤ 2 * dist Q R + 1 := by
  have hl : ∀ i, Noise.Level e.k (wireLevel n i) := by
    intro i
    apply h.level
    unfold wireLevel
    split <;> decide
  have a := noise.dist_est h.physical (by simp) hl hQ hR
  let x := e.palette.profile e.c.G (wireLevel n)
  change dist (e.showGas (x Q ⊗ₑ x 1)) (e.showGas (x R ⊗ₑ x 1)) ≤ _
  rw [Station.showGas, h.valid.dist_gas, dist_tens_tens_right]
  apply (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mp (abs_le.mp a).2)
    (temp_nonneg e.W)).trans
  rw [← mul_add, ← mul_assoc, h.temp_speed, one_mul]
  have tiny : Noise.tiny e.k ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  linarith only [tiny, mul_le_mul_of_nonneg_right loss (Cov.Point.dist_nonneg Q R)]

end Station.Healthy

namespace Farm

open scoped _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius in
lemma noise_fits (f : Farm P U) (Q : Cov.Point (Fin n)) :
    ∀ᶠ i in U.f, Noise.Fits (f i).k Q := by
  have g : Tendsto (fun i => Noise.bound (f i).k) U.f atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.87)).comp
      (tendsto_natCast_atTop_atTop.comp f.lim_k))
  filter_upwards [g.eventually (eventually_ge_atTop ‖Q.val‖),
    g.eventually (eventually_ge_atTop ‖Q.val⁻¹‖)] with i a b using ⟨a,b⟩

lemma Healthy.water_shift [Noise.Thermal] {f : Farm P U} (h : f.Healthy) (y : f.State)
    (Q R : Cov.Point (Fin n)) :
    ∀ᶠ i in U.f, dist ((y i).water n Q) ((y i).water n R) ≤ (f i).M := by
  filter_upwards [h.ok, f.noise n, f.noise_fits Q, f.noise_fits R,
    f.lim_loss.eventually (ge_mem_nhds zero_lt_one),
    f.lim_M.eventually (eventually_ge_atTop (2 * dist Q R + 1))]
    with i hi noise q r loss m using (hi.water_shift _ noise loss q r).trans m

end Farm

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
