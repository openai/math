module
public import OAI.NumberTheory.RankCircuits.MW.Tango.Panel

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW.Tango

open scoped OAI.NumberTheory.RankCircuits.Tally
open Finset Axis

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Finset ι}
  {X : Type*} [PseudoMetricSpace X]

open Panel
open Real (exp)
variable {n : ι}

/-- Standard full marks on K. -/
def standard (K : Finset ι) : Mark ι :=
  fun i => if i ∈ K then unit i else 0

lemma standard_empty : standard (∅ : Finset ι) = 0 := by
  funext i; simp [standard]

lemma in_standard (R : Subring ℝ) (i j : ι) : standard K i j ∈ R := by
  rw [standard]
  split
  · rw [unit, Pi.single_apply]
    split; exact R.one_mem; exact R.zero_mem
  · exact R.zero_mem

lemma valid_standard (R : Subring ℝ) (K : Finset ι) : Valid R (standard K) :=
  fun _ => Admits.of_in (in_standard R _)

/-- Probe mark. -/
def probe (K : Finset ι) (n : ι) (z : ι → ℝ) : Mark ι :=
  standard K + push (.single n) z

lemma probe_n (hn : n ∉ K) (z : ι → ℝ) :
    probe K n z n = z := by
  funext j
  simp [probe, standard, hn, push, Pole.vec]

lemma probe_other {i : ι} (hi : i ≠ n) (z : ι → ℝ) :
    probe K n z i = standard K i := by
  funext j
  simp [probe, push, Pole.vec, hi]


lemma probe_insert (hn : n ∉ K) :
    probe K n (unit n) = standard (insert n K) := by
  funext i
  by_cases hi : i=n
  · subst i; rw [probe_n hn,standard,ite_eq_left (mem_insert_self ..)]
  rw [probe_other hi]; simp [standard, hi]

lemma in_probe (R : Subring ℝ) (hn : n ∉ K)
    {z : ι → ℝ} (hz : ∀ i, z i ∈ R) (i j : ι) :
    probe K n z i j ∈ R := by
  by_cases hi : i=n
  · subst i; rw [probe_n hn]; exact hz _
  rw [probe_other hi]; exact in_standard R i j

def pick (K : Finset ι) (i : ι) : ℝ := if i ∈ K then 1 else 0
def atCol (n i : ι) : ℝ := if i = n then 1 else 0

lemma sum_pick (K : Finset ι) : (∑ i, pick K i) = K.card := by
  simp [pick]

lemma sum_atCol (n : ι) : (∑ i, atCol n i) = 1 := by simp [atCol]

lemma mass_standard (i : ι) : mass (standard K i) = pick K i := by
  rw [standard,pick]; split; exact mass_unit _; exact mass_zero

lemma mass_probe (hn : n ∉ K) (z : ι → ℝ) (i : ι) :
    mass (probe K n z i) = pick K i + mass z * atCol n i := by
  by_cases hi : i=n
  · subst i; rw [probe_n hn]; simp [pick,atCol,hn]
  rw [probe_other hi,mass_standard]; simp [atCol,hi]

lemma pick_pair (hn : n ∉ K) (r s t w : ℝ) :
    (∑ i, (r * pick K i + s * atCol n i) *
          (t * pick K i + w * atCol n i)) = r*t*K.card + s*w := by
  conv_rhs => rw [← sum_pick, ← mul_one (s*w), ← sum_atCol n]
  focus_sum
  intro i
  by_cases hi : i=n
  · subst i; simp [pick,atCol,hn]
  simp only [pick,atCol,ite_eq_right hi]; split <;> cash only

lemma atCol_pair {i j : ι} (h : i ≠ j) (r s t w : ℝ) :
    (∑ k, (r * atCol i k + s * atCol j k) *
          (t * atCol i k + w * atCol j k)) = r*t + s*w := by
  simpa [pick,atCol] using pick_pair (K := {i}) (n := j) (by simpa using h.symm) r s t w

lemma load_probe (p : Panel ι) (hn : n ∉ K) (z : ι → ℝ) :
    (∑ i, load p (probe K n z) i) = K.card + mass z := by
  rw [load_sum]
  simp_rw [mass_probe hn]
  rw [sum_add_distrib,sum_pick,← Finset.mul_sum,sum_atCol,mul_one]

def stage (hn : n ∉ K) : Axis K → Panel ι
  | a | b | g => straight
  | c i => tilt i.val n (ki_ne hn i)

def vr : Axis K → ℝ
  | a => K.card
  | b => 1
  | g => K.card + 1
  | c _ => 0

/-- Marker log velocities in stage eigenframe. -/
def vc (n : ι) : Axis K → ι → ℝ
  | a => fun j => 2 * pick K j + 0 * atCol n j
  | b => fun j => 0 * pick K j + 2 * atCol n j
  | g => fun j => 2 * pick K j + 2 * atCol n j
  | c i => fun j => 2 * atCol i.val j + -2 * atCol n j

lemma vr_bound (v : Axis K) : |vr v| ≤ K.card + 1 := by
  cases v <;> rw [vr] <;> cash

lemma vc_bound (n : ι) (v : Axis K) (i : ι) : |vc n v i| ≤ 4 := by
  cases v <;> simp only [vc,pick,atCol] <;> split <;> split <;> cash

lemma velocity_sq (hn : n ∉ K) (v : Axis K) :
    vr v * vr v + (∑ i, vc n v i * vc n v i)/2 = gram v v := by
  cases v
  case c i =>
    simp only [vr,vc,gram]
    rw [atCol_pair (ki_ne hn i), ite_eq_left trivial]; cash
  all_goals
    simp only [vr,vc,gram]
    rw [pick_pair hn]
    cash

lemma load_velocity (hn : n ∉ K) (v : Axis K) (z : ι → ℝ) :
    (∑ j, load (stage hn v) (probe K n z) j * (vr v + vc n v j)) =
    force z v := by
  simp_rw [mul_add]
  rw [sum_add_distrib,← Finset.sum_mul,load_probe _ hn]
  have dig j : load straight (probe K n z) j = 1 * pick K j + mass z * atCol n j := by
    rw [load_straight,mass_probe hn,one_mul]
  cases v
  case c i =>
    let p := tilt i.val n (ki_ne hn i)
    let f := load p (probe K n z)
    have d : f i.val - f n = 2*z i := by
      unfold f p
      rw [load_sub]
      simp_rw [probe_n hn, probe_other (ki_ne hn i)]
      rw [standard,ite_eq_left i.property]
      simp [unit,Pi.single_apply]
    have de : (∑ j, f j * vc n (c i) j) = 2*f i - 2*f n := by
      simp [vc,atCol,mul_add,sum_add_distrib]; cash
    change _ + (∑ j, f j * vc n (c i) j) = _
    rw [de,vr,force]
    cash -zeta
  all_goals
    simp only [vr,vc,stage,force,dig]
    rw [pick_pair hn]
    cash


def center (u : ℝ) : Cell ι := ⟨u, 0, 0⟩

/-- Flow for gradient K. -/
def flow (u : ℝ) (K : Finset ι) (t : ℝ) : Cell ι :=
  ⟨u, t*K.card, fun j => t * (2 * pick K j)⟩

def step (u : ℝ) (n : ι) (v : Axis K) (t : ℝ) : Cell ι :=
  ⟨u, t * vr v, fun j => t * vc n v j⟩

lemma flow_empty (u t : ℝ) :
    flow u (∅ : Finset ι) t = center u := by
  simp [flow, center, pick]
  rfl

lemma flow_start (u : ℝ) (K : Finset ι) : flow u K 0 = center u := by
  simp [flow, center]
  rfl

lemma step_a (u t : ℝ) (n : ι) (K : Finset ι) :
    step u n (a : Axis K) t = flow u K t := by simp [step,vr,vc,flow]

lemma step_b (u t : ℝ) (n : ι) (K : Finset ι) :
    step u n (b : Axis K) t = flow u {n} t := by
  simp [step,vr,vc,flow,pick,atCol]

lemma step_g (u t : ℝ) (hn : n ∉ K) :
    step u n (g : Axis K) t = flow u (insert n K) t := by
  have move (i : ι) : pick (insert n K) i = pick K i + atCol n i := by
    by_cases hi : i=n
    · subst i; simp [pick,atCol,hn]
    simp [pick,atCol,hi]
  simp [step,vr,vc,flow,card_insert_of_notMem hn,move,mul_add]

lemma tariff_center (u : ℝ) (p : Panel ι) (W : Mark ι) :
    tariff p W (center u) = ∑ i, load p W i := by simp [tariff,center]

lemma tariff_standard (u : ℝ) (p : Panel ι) (K : Finset ι) :
    tariff p (standard K) (center u) = K.card := by
  rw [tariff_center,load_sum]
  simp_rw [mass_standard]
  rw [sum_pick]

lemma rent_step (u t : ℝ) (n : ι) (v : Axis K)
    {B : ℝ} (hB : 0 ≤ B) (ht : |t| ≤ 1) :
    rent B (step u n v t) ≤ B * Fintype.card ι * exp 4 * exp u := by
  unfold rent
  rw [mul_assoc, mul_assoc, ← Real.exp_add,
    show (Fintype.card ι : ℝ) = (#(univ : Finset ι) : ℝ) by rw [card_univ]]
  refine mul_le_mul_of_nonneg_left ?_ hB
  focus_sum
  intro j
  rw [one_mul]
  apply Real.exp_le_exp.mpr
  simp only [step]
  cash [vc_bound n v j]

lemma rent_center (u : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    rent B (center u : Cell ι) ≤ B * Fintype.card ι * exp 4 * exp u := by
  simp [rent,center]
  cash [Real.add_one_le_exp 4,Real.exp_pos u]

lemma tariff_step (hn : n ∉ K) (v : Axis K) {t : ℝ}
    (ht : |t| * (K.card + 5) ≤ 1) (u : ℝ) {z : ι → ℝ} (hz : mass z ≤ 2) :
    tariff (stage hn v) (probe K n z) (step u n v t) ≤
      K.card + mass z + t * force z v + (K.card+5:ℝ)^3*t^2 := by
  let D : ℝ := K.card + 5
  calc
    _ ≤ K.card + mass z + t * force z v + (K.card+mass z) * (D^2*t^2) := by
      rw [← load_velocity hn, ← load_probe (stage hn v) hn z]
      unfold tariff
      focus_sum
      intro j
      simp only [step]
      rw [← mul_add]
      let r := vr v + vc n v j
      have hr : |r| ≤ D := by cash only [vr_bound v,vc_bound n v j]
      have htr : |t*r| ≤ 1 := by rw [abs_mul]; cash only [ht,hr]
      have ex : exp (t*r) ≤ 1 + t*r + D^2*t^2 := by
        cash -zeta only [hr,D^2-r^2,Real.abs_exp_sub_one_sub_id_le htr]
      dsimp only [r] at ex
      cash -zeta only [ex,load_nn (stage hn v) (probe K n z) j]
    _ ≤ _ := by cash only [hz]

lemma speed_step (hn : n ∉ K) (v : Axis K) (u t : ℝ) :
    sep (center u) (step u n v t) = t^2 * gram v v := by
  rw [← velocity_sq hn]
  simp only [sep,center,step,Pi.zero_apply]
  atom_sum +square
  cash

lemma gram_bound (v : Axis K) :
    gram v v ≤ (K.card + 5 : ℝ)^2 := by
  cases v <;> simp only [gram,ite_true] <;> cash

lemma speed_flow (K : Finset ι) (u t : ℝ) :
    sep (center u) (flow u K t) = t^2 * (K.card * (K.card+2)) := by
  have sel : (∑ i, (0 - t * (2 * pick K i))^2) = t^2 * 4 * K.card := by
    rw [← sum_pick]
    focus_sum; intro i; rw [pick]; split <;> cash
  simp only [center,flow,sep,Pi.zero_apply]
  rw [sel]; cash

end OAI.NumberTheory.RankCircuits.MW.Tango
