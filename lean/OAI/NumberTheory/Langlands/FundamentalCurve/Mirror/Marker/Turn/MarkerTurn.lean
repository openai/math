module

public import OAI.NumberTheory.Langlands.ED.Code.Unary
public import OAI.NumberTheory.Langlands.ED.Code.Slices
public import OAI.NumberTheory.Langlands.ED.Code.Vector
public import OAI.NumberTheory.Langlands.ED.Code.Phases

/-!
# Matrix calculation for saturation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED ED.Torsion ED.Code
open scoped Matrix

namespace Marker.Turn

open Matrix

abbrev Col := Fin 2 → ℤ
abbrev Point := Fin 2 → P
abbrev M := Matrix (Fin 2) (Fin 2) ℤ

def r : Col := ![1,0]
def b : Col := ![0,1]
def q (B : M) : Col := ![-B 0 1, B 0 0]

lemma r_ne : r ≠ 0 := fun h => by simpa [r] using congrFun h 0
lemma b_ne : b ≠ 0 := fun h => by simpa [b] using congrFun h 1

lemma deg_r (B : M) : deg B r = B 0 0 := by
  simp [deg, r, mulVec, dotProduct, Fin.sum_univ_two]

lemma deg_q (B : M) : deg B (q B) = B 0 0 * B.det := by
  simp [deg, q, mulVec, dotProduct, Fin.sum_univ_two, det_fin_two]
  ring

variable {B : M}

lemma q_ne (ha : B 0 0 ≠ 0) : q B ≠ 0 := fun h =>
  ha (by simpa [q] using congrFun h 1)

/-- Affine point at which to read. -/
def w (B : M) (η s t : P) : Point :=
  along (q B) ![s,0] (t+η/B.det)

attribute [local simp] Matrix.vecHead Matrix.vecTail

lemma row (B : M) (η t s) : along r (w B η 0 t) s = w B η s t := by
  funext i; fin_cases i <;> simp [r, w, along, add_comm]

lemma col (B : M) (η s t) : along (q B) (w B η s 0) t = w B η s t := by
  simp [w, ←along_add,add_comm]

lemma twist_r (B : M) (η t) : twist B 0 r (w B η 0 t) = 0 := by
  simp [twist,r,w,q,along,mulVec,dotProduct,Fin.sum_univ_two]
  ring

lemma twist_q (hs : B.IsSymm) (hd : B.det ≠ 0) (η s) :
    twist B 0 (q B) (w B η s 0) = (B 0 0:P)*η := by
  rw [w, twist_along, deg_q]
  have : twist B 0 (q B) ![s,0] = 0 := by
    simp [twist,q,mulVec,dotProduct,Fin.sum_univ_two,hs.apply 0 1]
    ring
  rw [this, zero_add, zero_add, Int.cast_mul, mul_assoc,
    mul_div_cancel₀ _ (by exact_mod_cast hd)]

lemma twist_b (hd : B.det ≠ 0) (η s t) :
    twist B 0 b (w B η s t) = (B 1 0:P)*s + B.det*t + η := by
  have hd' : (B.det:P) ≠ 0 := by exact_mod_cast hd
  simp [twist,b,w,q,along,mulVec,dotProduct,Fin.sum_univ_two]
  field_simp
  simp [det_fin_two]
  ring

lemma move (ha : B 0 0 ≠ 0) (η s t l) :
    along b (w B η s t) l = w B η (s+(B 0 1:P)*(l/B 0 0)) (t+l/B 0 0) := by
  funext i
  fin_cases i <;> simp [b,w,q,along]
  · ring
  · linear_combination -mul_div_cancel₀ l (show (B 0 0:P) ≠ 0 by exact_mod_cast ha)

lemma spans (ha : B 0 0 ≠ 0) (η) (x : Point) : ∃ s t, w B η s t = x := by
  let t : P := x 1 / B 0 0
  refine ⟨x 0+t*B 0 1,t-η/B.det,?_⟩
  funext i
  fin_cases i <;> simp [w,q,along]
  dsimp [t]; rw [div_mul_cancel₀ _ (by exact_mod_cast ha)]

variable [Phases] [PhaseLaws]

lemma move_phase (ha : B 0 0 ≠ 0) (η t l : P) :
    phase (-(B 0 0:P)*η) (t+l/B 0 0) =
      phase (-(B 0 0:P)*η) t * phase l η := by
  rw [phase_add_right]
  congr 1
  rw [neg_mul, phase_neg_left, phase_swap l η,
    ← zsmul_eq_mul, phase_zsmul_left, ← phase_zsmul_right,
    zsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast ha)]

variable {V : Type} [AddCommGroup V] [Module K0 V]

def mult (B : M) (l s t : P) :=
  multiplier (deg B b) ((B 1 0:P)*s + B.det*t) l 0

def op (B : M) (l : P) : Module.End K0 (P → P → V) where
  toFun f s t := (mult B l s t)⁻¹ • f (s+(B 0 1:P)*(l/B 0 0)) (t+l/B 0 0)
  map_add' _ _ := funext fun _ => funext fun _ => smul_add ..
  map_smul' _ _ := funext fun _ => funext fun _ => smul_comm ..

def plot (B : M) (η : P) (f : Point → V) (s t : P) : V :=
  phase (-(B 0 0:P)*η) t • f (w B η s t)

def DeckLaw (B : M) (f : Point → V) : Prop :=
  ∀ x l, Period l →
    f (along b x l) = multiplier (deg B b) (twist B 0 b x) l 0 • f x

lemma eigen (ha : B 0 0 ≠ 0) (hd : B.det ≠ 0) {f : Point → V} (hf : DeckLaw B f)
    (η) {l} (hl : Period l) :
    op B l (plot B η f) = phase l η ^ 2 • plot B η f := by
  funext s t
  simp only [op, LinearMap.coe_mk, AddHom.coe_mk, plot, Pi.smul_apply]
  rw [← move ha, hf _ _ hl, move_phase ha, twist_b hd]
  have he u : multiplier (deg B b) (u+η) l 0 =
      multiplier (deg B b) u l 0 * phase l η := by
    rw [multiplier,multiplier,←add_assoc,phase_add_right,mul_assoc]
  rw [he]
  simp only [smul_smul,mult]
  congr 1
  field_simp [multiplier_ne]

variable [Division] [TorsionData] [UnaryLaws]

lemma inject {ι : Type} [Fintype ι] (ha : B 0 0 ≠ 0) (hd : B.det ≠ 0)
    {η : ι → P} (hi : Function.Injective (red ∘ η))
    {f : ι → Point → V} (hf : ∀ i, DeckLaw B (f i))
    (hz : ∑ i, plot B (η i) (f i) = 0) : ∀ i, f i = 0 := by
  let u (i : ι) (l : lattice) := phase l (η i) ^ 2
  have hu : Function.Injective u := by
    intro i j e
    apply hi
    refine red_eq_iff.mpr ((phase_detect _).mpr (fun l hl => ?_))
    have he : phase l (η i) ^ 2 = phase l (η j) ^ 2 := congrFun e ⟨l,hl⟩
    rw [phase_sub_right,div_pow,he,div_self (pow_ne_zero _ (phase_ne _ _))]
  intro i
  have he := eigen_independent (fun l : lattice => op B l) u hu
    (fun j _ l => eigen ha hd (hf j) (η j) l.property) hz i (Finset.mem_univ _)
  funext x
  obtain ⟨s,t,rfl⟩ := spans ha (η i) x
  exact (smul_eq_zero.mp (congrFun (congrFun he s) t)).resolve_left (phase_ne _ _)

end Marker.Turn

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
