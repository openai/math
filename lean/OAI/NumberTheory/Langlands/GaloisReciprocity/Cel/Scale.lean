module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Corona.Weight
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sunny
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Band

/-!
# Charges of sample arrays
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


abbrev Grid (L : Lab) := Spot L → Frame L

def sample : Score L →ₗ[ℂ] Grid L := LinearMap.pi mark

lemma sample_eq (F : Score L) (p) : sample F p = mark p F := rfl

def unroll (Y : Grid L) : Tiles L := fun p => Y p

namespace Corona

variable (s : Corona L)

def atom (Y Z : Grid L) (p : Spot L) : ℝ := s.m p * (⟪Y p,Z p⟫_ℂ).re

def scale (Y : Grid L) : ℝ≥0∞ := ∑' p, ENNReal.ofReal (s.atom Y Y p)

def ratio (Y Z : Grid L) : ℝ := ∑' p, s.atom Y Z p

variable (Y Z : Grid L)

lemma atom_diag (p) : s.atom Y Y p = s.m p * ‖Y p‖^2 := by
  simp [atom,inner_self_eq_norm_sq_to_K,pow_two]

lemma atom_pos : 0 ≤ s.atom Y Y := fun _ => by
  rw [atom_diag]; exact mul_nonneg (s.m_pos _) (sq_nonneg _)

lemma ratio_pos : 0 ≤ s.ratio Y Y := tsum_nonneg (s.atom_pos _)

lemma atom_symm : s.atom Y Z = s.atom Z Y := by
  funext p
  rw [atom, atom, ←inner_conj_symm, Complex.conj_re]

lemma atom_le (p) : |s.atom Y Z p| ≤ s.m p * (‖Y p‖ * ‖Z p‖) := by
  rw [atom, abs_mul, abs_of_nonneg (s.m_pos _)]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    (norm_inner_le_norm ..)) (s.m_pos _)

lemma atom_add (W) : s.atom Y (Z+W) = s.atom Y Z + s.atom Y W := by
  funext; simp [atom, inner_add_right,mul_add]

lemma atom_smul (c : ℝ) : s.atom Y (c • Z) = c • s.atom Y Z := by
  funext p
  simp only [atom,Pi.smul_apply]
  rw [← Complex.coe_smul, inner_smul_right, Complex.re_ofReal_mul, smul_eq_mul,mul_left_comm]

lemma ratio_symm : s.ratio Y Z = s.ratio Z Y := by
  rw [ratio,atom_symm,ratio]

lemma ratio_smul (c : ℝ) : s.ratio Y (c • Z) = c * s.ratio Y Z := by
  rw [ratio, atom_smul,ratio]
  exact tsum_mul_left

lemma scale_charge : s.scale Y = charge s.m (unroll Y) := by
  simp only [scale,charge,atom_diag,unroll, Frame.sq_eq]

variable {Y Z}

lemma scale_bound {c : ℝ}
    (h : ∀ p, s.m p ≠ 0 → ‖Y p‖ ≤ c * ‖Z p‖) :
    s.scale Y ≤ ENNReal.ofReal (c^2) * s.scale Z := by
  rw [scale,scale,← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro p
  rw [← ENNReal.ofReal_mul (sq_nonneg _), atom_diag,atom_diag]
  by_cases hp : s.m p = 0
  · simp [hp]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_left_comm (c^2), ←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h p hp) _) (s.m_pos _)

lemma scale_eq (h : Summable (s.atom Y Y)) :
    s.scale Y = ENNReal.ofReal (s.ratio Y Y) := by
  rw [scale,ratio, ENNReal.ofReal_tsum_of_nonneg (s.atom_pos _) h]

def Q (F : Score L) := s.scale (sample F)

def pair (F G : Score L) := s.ratio (sample F) (sample G)

def q (F : Score L) := s.pair F F

variable (F G : Score L)

lemma Q_charge : s.Q F = charge s.m (tiles F) := by
  rw [Q,scale_charge]; congr 1; funext p; exact coe_mark F p

lemma Q_contract :
    s.Q (F*G) ≤ ENNReal.ofReal (ink G ^ 2) * s.Q F := by
  apply s.scale_bound
  intro p _
  rw [mul_comm]
  exact norm_mark_mul ..

lemma q_pos : 0 ≤ s.q F := s.ratio_pos _

lemma pair_symm : s.pair F G = s.pair G F := s.ratio_symm ..

lemma pair_smul (c : ℝ) : s.pair F (c • G) = c * s.pair F G := by
  rw [pair, sample.map_smul_of_tower, ratio_smul, pair]

@[simp] lemma pair_zero : s.pair F 0 = 0 := by simpa using s.pair_smul F 0 0

@[simp] lemma q_zero : s.q 0 = 0 := s.pair_zero _

lemma q_smul (c : ℝ) : s.q (c • F) = c^2 * s.q F := by
  rw [q,pair_smul,pair_symm,pair_smul,q,←mul_assoc,pow_two]

lemma pair_shift (t) : s.pair (shift t F) (shift t G) = s.pair F G := by
  apply tsum_congr
  intro p
  simp only [atom,sample_eq,mark_shift]
  rw [inner_smul_left,inner_smul_right]
  rw [← mul_assoc (conj _), ←Complex.exp_conj,←Complex.exp_add]
  simp

lemma q_shift (t) : s.q (shift t F) = s.q F := s.pair_shift ..

variable {G}

lemma summable_marks (hg : Fine G) :
    Summable (fun p => s.m p * ‖mark p G‖) := by
  obtain ⟨T,h⟩ := hg.band
  exact s.summable_quick (fun _ => norm_nonneg _)
    (T := T) (fun _ hp => by rw [h.out hp,norm_zero]) hg.quick_mark

lemma summable_atoms (hg : Fine G) :
    Summable (s.atom (sample F) (sample G)) := by
  obtain ⟨c,hc⟩ := mark_bound F
  refine ((s.summable_marks hg).mul_left c).of_norm_bounded fun p => ?_
  rw [mul_left_comm]
  exact (s.atom_le _ _ p).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hc p) (norm_nonneg _)) (s.m_pos _))

lemma pair_add {H} (hg : Fine G) (hh : Fine H) :
    s.pair F (G+H) = s.pair F G + s.pair F H := by
  rw [pair,ratio,map_add,atom_add]
  exact (s.summable_atoms F hg).tsum_add (s.summable_atoms F hh)

variable {F}

lemma q_add (hf : Fine F) (hg : Fine G) :
    s.q (F+G) = s.q F + s.q G + 2*s.pair F G := by
  rw [q,s.pair_add _ hf hg,pair_symm,pair_symm s (F+G),
    s.pair_add _ hf hg, s.pair_add _ hf hg,pair_symm s G]
  unfold q
  ring

lemma Q_eq (hf : Fine F) : s.Q F = ENNReal.ofReal (s.q F) :=
  s.scale_eq (s.summable_atoms F hf)

lemma q_contract (hf : Fine F) (G : Score L) :
    s.q (F*G) ≤ ink G ^ 2 * s.q F := by
  have h := s.Q_contract F G
  rw [s.Q_eq (hf.mul_right _),s.Q_eq hf,← ENNReal.ofReal_mul (sq_nonneg _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) (s.q_pos _))).mp h

end Corona

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
