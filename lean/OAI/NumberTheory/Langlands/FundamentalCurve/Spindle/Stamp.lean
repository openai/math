module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.CarrierWave

/-!
# Reading plane labels
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

namespace Stamp

def left : Plane := ![1,0]
def right : Plane := ![0,1]

def decode (a b c : ℝ) : Triple :=
  let z := (c-a-b)/2
  ![a-z,b-z,z]

lemma recover (t : Triple) :
    decode (diag t left) (diag t right) (diag t (left+right)) = t := by
  funext i; fin_cases i <;> simp [decode, diag, form, left, right] <;> ring

def read (x : Plane) : Triple →ₗ[ℝ] ℝ where
  toFun t := diag t x
  map_add' := by intros; simp [diag, form]; ring
  map_smul' := by intros; simp [diag, form]; ring

lemma read_eq (x : Plane) (t : Triple) : read x t = diag t x := rfl

lemma ext_zero {t : Triple} (ht : ∀ x, diag t x = 0) : t = 0 := by
  rw [← recover t, ht, ht, ht]
  funext i; fin_cases i <;> simp [decode]

variable {ι : Type}

private lemma cast_lr (p : Matrix ι (Fin 2) ℝ) (x : Plane) :
    castProbe M p x 1 =
    x 0 • castProbe M p left 1 + x 1 • castProbe M p right 1 := by
  funext i
  simp [castProbe, Matrix.mulVec, dotProduct, Fin.sum_univ_two, left, right,
    smul_smul, ← add_smul, mul_comm]

private lemma dyad (u v : M.Probe ι) (a b : ℝ) :
    M.dyad (a • u) (b • v) = (a*b) • M.dyad u v := by
  ext i j : 1; simp [ModeAlg.dyad, smul_smul, mul_comm]

lemma label_exists [Fintype ι] (p : Matrix ι (Fin 2) ℝ) (G : M.Sq ι) :
    ∃ t : Triple, ∀ x, diag t x = M.eval G (slotSq M p x) := by
  let a := castProbe M p left 1
  let b := castProbe M p right 1
  refine ⟨decode (M.eval G (M.square a)) (M.eval G (M.square b))
    (M.eval G (M.square (a+b))), fun x => ?_⟩
  rw [slotSq, cast_lr]
  change _ = M.eval G (M.square (x 0 • a + x 1 • b))
  simp [diag, form, decode, M.square_add, dyad, M.square_smul]
  ring

end Stamp

namespace Sleeve
variable [Measured C] {X : C} {l : Sleeve S X}
variable {p : l.Band} {g : Fin l.n → Triple}

lemma labels_exists (l : Sleeve S X) (p : l.Band) :
    ∃ g, l.Labels p g :=
  ⟨fun _ => (Stamp.label_exists p _).choose,
    fun _ _ => (Stamp.label_exists p _).choose_spec⟩

lemma Labels.smul (h : l.Labels p g) (a : ℝ) : l.Labels (a • p) (a^2 • g) := by
  intro i hi x
  rw [Pi.smul_apply, ← Stamp.read_eq, map_smul, Stamp.read_eq, h i hi, slotSq_smul, map_smul]

lemma labels_zero (l : Sleeve S X) : l.Labels 0 0 := by
  obtain ⟨g,hg⟩ := l.labels_exists 0
  simpa using hg.smul 0

lemma prob_congr {a b : Fin l.n → ℝ} (h : ∀ i, l.F.mass i ≠ 0 → a i = b i) :
    ∑ i, l.prob i * a i = ∑ i, l.prob i * b i :=
  Finset.sum_congr rfl fun i _ => by
    by_cases he : l.F.mass i = 0
    · simp [prob, he]
    · rw [h i he]

lemma Labels.fee_eq (h : l.Labels p g) (σ x i) (hi : l.F.mass i ≠ 0) :
    fee p σ (l.slope i) x = diag (g i) x + fee p σ l.mean x := by
  rw [h i hi, M.sub_eval, LinearMap.sub_apply, fee, fee]; ring

variable [LengthComplete C] [Abel N] [Measured N]

lemma Labels.sum_diag (h : l.Labels p g) (hl : l.Valid) (L : S.Laws) (x) :
    ∑ i, l.prob i * diag (g i) x = 0 := by
  calc
  _ = ∑ i, l.prob i * M.eval (l.slope i - l.mean) (slotSq M p x) :=
    prob_congr fun i hi => h i hi _
  _ = 0 := by
    simp only [M.sub_eval, LinearMap.sub_apply, mul_sub, Finset.sum_sub_distrib,
      l.slope_avg L, ← Finset.sum_mul, hl.sum_prob, one_mul, sub_self]

lemma Labels.sum (h : l.Labels p g) (hl : l.Valid) (L : S.Laws) (j) :
    ∑ i, l.prob i * g i j = 0 := by
  have v : ∑ i, l.prob i • g i = 0 := Stamp.ext_zero fun x => by
    rw [← Stamp.read_eq, map_sum]
    simpa only [map_smul, Stamp.read_eq, smul_eq_mul] using h.sum_diag hl L x
  simpa using congrFun v j

lemma Labels.sum_sq_le (h : l.Labels p g) (hl : l.Valid) (L : S.Laws) (σ x) :
    ∑ i, l.prob i * (diag (g i) x)^2 ≤ ∑ i, l.prob i * (fee p σ (l.slope i) x)^2 := by
  simp only [sq]
  let a := fee p σ l.mean x
  calc
  _ ≤ ∑ i, l.prob i * ((diag (g i) x + a)*(diag (g i) x + a)) := by
    rw [moment_add _ hl.sum_prob a a (fun i => diag (g i) x) (fun i => diag (g i) x),
      h.sum_diag hl L, zero_mul, mul_zero, add_zero, add_zero]
    exact le_add_of_nonneg_right (mul_self_nonneg a)
  _ = _ := prob_congr fun i hi => by rw [h.fee_eq σ x i hi]

end Sleeve

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
