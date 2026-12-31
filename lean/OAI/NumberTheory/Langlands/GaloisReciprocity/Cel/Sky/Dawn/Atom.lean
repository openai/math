module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Color
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Dawn
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Blend

/-! Atomic tape estimates at Dawn. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Multiplicative
open scoped Classical NNReal ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
open TimeGroup

namespace Dawn

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  {C : Type} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [CompactSpace C] [T2Space C] [SecondCountableTopology C]
  {l : Label K C} {e A : Amp} {I : Finset ℤ}
  {L : Lens l e A I} (d : Dawn L)

def point (a : d.g.Col) (o : I → d.F.Part) : Tape e C :=
  (d.g.sample a, fun i => if h : i ∈ I then d.F.rep (o ⟨i,h⟩) else l.mark 1)

def weight (p : d.g.Col × (I → d.F.Part)) : ℝ :=
  (d.g.w / e.val) * d.q p.1 p.2

lemma weighs : Weighs Finset.univ d.weight where
  nonneg p _ := mul_nonneg (div_nonneg d.g.pos.le e.pos.le) (d.nonneg ..)
  sum := by
    simp only [Fintype.sum_prod_type, weight]
    simp_rw [← Finset.mul_sum, d.sum_one]
    simp only [Finset.mul_sum, mul_one]
    rw [← Finset.sum_div, d.g.sum, div_self e.pos.ne']

def law : ProbabilityMeasure (Tape e C) :=
  ⟨blend Finset.univ d.weight (fun p => Measure.dirac (d.point p.1 p.2)),
    d.weighs.prob (fun _ _ => inferInstance)⟩

lemma integral (f : Tape e C → ℝ) :
    e.val * ∫ t, f t ∂d.law.toMeasure =
      ∑ a, ∑ o, d.g.w * d.q a o * f (d.point a o) := by
  unfold law
  change _ * ∫ t, f t ∂(blend ..) = _
  rw [d.weighs.integral, Fintype.sum_prod_type]
  swap
  · exact fun _ _ => integrable_dirac (by finiteness)
  simp only [integral_dirac, weight, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun o _ => ?_
  rw [← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ e.pos.ne']

lemma law_ae {P : Tape e C → Prop} (h : ∀ a o, 0 < d.q a o → P (d.point a o)) :
    ∀ᵐ t ∂d.law.toMeasure, P t :=
  blend_ae fun _ _ hp =>
    by
      rw [ae_dirac_eq]
      exact h _ _ (pos_of_mul_pos_right hp (div_nonneg d.g.pos.le e.pos.le))

def sample (f : Page C A) (s : Finset ℤ) (a : d.g.Col) : Script A I d.F.Part :=
  fun i b => if i.val ∈ s then
    f (ofAdd (tick e i.val (d.g.sample a).val), d.F.rep b)
    else ⊥

def printWall (f : Page C A) (s : Finset ℤ) : Profile K :=
  wall d.g d.F Finset.univ (d.sample f s)

lemma sample_point (f : Page C A) {s a} {i : I} (hi : i.val ∈ s) (o) :
    d.sample f s a i (o i) = f (lane i.val (d.point a o)) := by
  simp [sample, hi, lane, point]

lemma quote (f g : Page C A) {H} (h : L.long ≤ H) :
    let pred := e.val * ∫ t, play I f g t ∂d.law.toMeasure
    let fee := L.fee H (d.printWall f I) (d.printWall g I)
    pred ≤ Real.exp d.g.w ^ 3 * fee ∧ fee ≤ Real.exp d.g.w ^ 3 * pred := by
  have eq (a o) :
      clash (d.r.r a).γ (hue (d.sample f I a) o) (hue (d.sample g I a) o) =
        d.g.w * play I f g (d.point a o) := by
    unfold play clash hue
    simp only [d.r.gamma, d.sample_point _ (Subtype.property _), Finset.mul_sum]
    simp_rw [mul_assoc]
    rfl
  have h' := d.price H h (d.sample f I) (d.sample g I)
  dsimp only at h' ⊢
  simp_rw [eq, ← mul_assoc, mul_comm (d.q _ _) d.g.w] at h'
  rw [d.integral]
  exact h'

lemma lane_bound (f : Page C A) {i} (hi : i ∈ I) :
    e.val * ∫ t, (f (lane i t)).val ∂d.law.toMeasure ≤
      Real.exp d.g.w ^ 3 * (d.printWall f {i}).mass := by
  rw [d.integral, printWall, d.r.wall_mass, Finset.mul_sum]
  let j : I := ⟨i, hi⟩
  refine Finset.sum_le_sum fun a _ => ?_
  let x := d.sample f {i} a
  have h (o) : f (lane i (d.point a o)) = x j (o j) :=
    (d.sample_point f (i := j) (s := {i}) (Finset.mem_singleton_self _) o).symm
  simp_rw [h, mul_assoc d.g.w, ← Finset.mul_sum]
  rw [Rig.mass, d.r.width, mul_left_comm _ d.g.w]
  apply mul_le_mul_of_nonneg_left _ d.g.pos.le
  rw [Finset.mul_sum]
  refine le_trans ?_ (Finset.single_le_sum (fun k _ => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun b _ => mul_nonneg ((d.r.r a).nonneg b)
      (x k b).property.1)) (Finset.mem_univ j))
  rw [Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum fun b _ =>
    (mul_le_mul_of_nonneg_right (d.marginal a j b) (x j b).property.1).trans
      (mul_assoc ..).le)
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

end Dawn
end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
