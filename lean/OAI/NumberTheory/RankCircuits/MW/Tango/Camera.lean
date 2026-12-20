module
public import OAI.NumberTheory.RankCircuits.MW.Tango.Tango
public import OAI.NumberTheory.RankCircuits.SPD.Metric

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW.Tango

open scoped OAI.NumberTheory.RankCircuits.Tally
open Finset Axis

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Finset ι}
  {X : Type*} [PseudoMetricSpace X]

open Panel Matrix
open Real (exp)
open scoped Matrix.Norms.Frobenius
variable {n : ι}

def Pole.real (q : Pole ι) (j : ι) : ℝ := q.vec j

def frame (p : Panel ι) : Matrix ι ι ℝ := .of fun i j =>
  (p.pole i).real j / √(p.pole i).size

lemma frame_straight : frame (straight : Panel ι) = 1 := by
  ext i j
  rw [one_apply]
  simp [frame,Panel.pole,Pole.size,Pole.real,Pole.vec,Pi.single_apply,eq_comm]

lemma frame_tilt_l {i j : ι} (h : i ≠ j) (k : ι) :
    frame (tilt i j h) i k = (atCol i k + atCol j k) / √2 := by
  simp [frame,Panel.pole,Pole.size,Pole.real,Pole.vec,Pi.single_apply,atCol]

lemma frame_tilt_r {i j : ι} (h : i ≠ j) (k : ι) :
    frame (tilt i j h) j k = (atCol i k - atCol j k) / √2 := by
  simp [frame,Panel.pole,h.symm,Pole.size,Pole.real,Pole.vec,Pi.single_apply,atCol]

lemma frame_orth (p : Panel ι) : (frame p)ᵀ * frame p = 1 := by
  ext x y
  simp only [Matrix.mul_apply,transpose_apply]
  have base : (∑ k, atCol k x * atCol k y) = (1 : Matrix ι ι ℝ) x y := by
    simp [atCol,one_apply]
  cases p with
  | straight =>
    simp [frame_straight,one_apply,eq_comm]
  | tilt i j h =>
    rw [replace_two _ (fun k => atCol k x * atCol k y) h,base]
    · rw [frame_tilt_l,frame_tilt_l,frame_tilt_r,frame_tilt_r]
      have E : (√(2:ℝ))⁻¹ ^ 2 = 1/2 := by rw [inv_pow,Real.sq_sqrt (by cash)]; cash
      cash only [E, atCol i x * atCol i y + atCol j x * atCol j y]
    intro k hi hj
    simp [frame,Panel.pole,hi,hj,Pole.size,Pole.real,Pole.vec,Pi.single_apply,atCol]

def axes (p : Panel ι) : GL ι ℝ :=
  ⟨frame p,(frame p)ᵀ,mul_eq_one_comm.mpr (frame_orth p),frame_orth p⟩

def marker (p : Panel ι) (c : ι → ℝ) : SPD ι := SPD.flat (axes p) c

lemma marker_straight (c : ι → ℝ) : marker straight c = SPD.diagE c := by
  have : (axes straight : GL ι ℝ) = 1 := Units.ext frame_straight
  rw [marker,this,SPD.flat_one]


lemma marker_zero (p : Panel ι) : marker p 0 = 1 := by
  rw [marker,SPD.flat_zero]
  apply SPD.ext
  rw [SPD.mat_pull,SPD.mat_one,mul_one]
  exact frame_orth p

lemma marker_trace (p : Panel ι) (c : ι → ℝ) :
    (marker p c).mat.trace = ∑ i, exp (c i) := by
  rw [marker,SPD.flat,SPD.mat_pull,Matrix.trace_mul_cycle,SPD.mat_diagE]
  have eq : (axes p).val * (axes p).valᵀ = 1 := Units.val_inv _
  rw [eq,one_mul,Matrix.trace_diagonal]

lemma frame_pole (p : Panel ι) (i : ι) :
    (axes p).val *ᵥ (p.pole i).real = Pi.single i √(p.pole i).size := by
  have inverse : (p.pole i).real = (frame p)ᵀ *ᵥ Pi.single i √(p.pole i).size := by
    ext j
    simp [frame,mulVec,dotProduct,Pi.single_apply]
    cash [Pole.size_pos (p.pole i)]
  rw [inverse, mulVec_mulVec, show (axes p).val * (frame p)ᵀ = 1 from Units.val_inv _,
    one_mulVec]

lemma marker_eval (p : Panel ι) (c : ι → ℝ) (i : ι) :
    (marker p c).eval (p.pole i).real = exp (c i) * (p.pole i).size := by
  rw [marker,SPD.eval_flat,frame_pole]
  simp [Pi.single_apply,apply_ite (fun x : ℝ => x^2),Real.sq_sqrt (Pole.size_pos _).le]

private lemma exp_pair {x y t : ℝ} (ht : t ≤ 1/16)
    (hx : |x| ≤ 4*t) (hy : |y| ≤ 4*t) :
    (-exp (-x) - -exp (-y)) * (exp x - exp y) ≤ (1+20*t)*(x-y)^2 := by
  have one (u : ℝ) (hu : |u| ≤ 8*t) : |exp u - 1| ≤ (1+8*t)*|u| := by
    have h := Real.abs_exp_sub_one_sub_id_le (by cash only [ht,hu] : |u| ≤ 1)
    cash only [h,hu, sq_abs u]
  calc
    _ = -(exp (x-y)-1)*(exp (y-x)-1) := by
      have j (u : ℝ) : exp u * exp (-u) = 1 := by rw [← Real.exp_add]; simp
      rw [sub_eq_add_neg x y,sub_eq_add_neg y x,Real.exp_add,Real.exp_add]
      cash only [j x,j y]
    _ ≤ ((1+8*t)*|x-y|)^2 := by
      have hx' := one (x-y) (by cash)
      have hy' := one (y-x) (by cash)
      rw [abs_sub_comm y x] at hy'
      cash only [hx',hy']
    _ ≤ _ := by
      rw [mul_pow,sq_abs]
      cash only [ht,show 0 ≤ t by cash, (1+20*t) - (1+8*t)^2]

lemma marker_dsq (p q : Panel ι) (x y : ι → ℝ) {t : ℝ} (ht : t ≤ 1/16)
    (hx : ∀ i, |x i| ≤ 4*t) (hy : ∀ i, |y i| ≤ 4*t) :
    (marker p x).dsq (marker q y) ≤
      (1+20*t)*‖(marker p x).logm - (marker q y).logm‖^2 := by
  apply le_trans (SPD.dsq_le_defect _ _)
  rw [SPD.frob_sq_trace, transpose_sub, SPD.transpose_logm, SPD.transpose_logm]
  have op : 1 = SPD.flat (axes p) 0 := (marker_zero _).symm
  have oq : 1 = SPD.flat (axes q) 0 := (marker_zero _).symm
  have eq (P Q : SPD ι) : P.defect Q =
      ((P.specFn (fun u => -exp (-u)) - Q.specFn (fun u => -exp (-u))) *
        (P.specFn exp - Q.specFn exp)).trace := by
    rw [SPD.specFn_negExp,SPD.specFn_negExp,SPD.specFn_exp,SPD.specFn_exp]
    rw [neg_sub_neg]
    rfl
  rw [eq]
  unfold marker SPD.logm
  rw [SPD.overlap op oq, SPD.overlap op oq]
  focus_sum; intro i
  focus_sum; intro j
  simp only [id_eq]
  cash only [exp_pair ht (hx i) (hy j)]


namespace Camera

def cross (i j : ι) : Matrix ι ι ℝ := .of fun k l =>
  2 * (atCol i k * atCol j l + atCol j k * atCol i l)

/-- Marker log velocities in world coordinates. -/
def velocity (n : ι) : Axis K → Matrix ι ι ℝ
  | c i => cross i.val n
  | v => diagonal (vc n v)

lemma log_mix (hn : n ∉ K) (u t : ℝ) (i : K) :
    (marker (stage hn (c i)) (step u n (c i) t).c).logm = t • cross i.val n := by
  let p := tilt i.val n (ki_ne hn i)
  change (marker p _).logm = _
  have op : 1 = SPD.flat (axes p) 0 := (marker_zero _).symm
  rw [marker, SPD.logm, SPD.specFn_flat op]
  simp only [SPD.flatOp,id_eq]
  change (frame p)ᵀ * diagonal _ * frame p = _
  ext k l
  rw [Matrix.mul_apply,sum_two _ (ki_ne hn i)]
  simp only [mul_diagonal,transpose_apply,step,vc,Matrix.smul_apply,smul_eq_mul]
  rw [sum_eq_zero,add_zero]
  · unfold p
    rw [frame_tilt_l,frame_tilt_l,frame_tilt_r,frame_tilt_r]
    simp only [cross,Matrix.of_apply]
    simp only [atCol,ite_eq_left,ite_eq_right (ki_ne hn i),ite_eq_right (ki_ne hn i).symm]
    have E : (√(2:ℝ))⁻¹ ^ 2 = 1/2 := by rw [inv_pow,Real.sq_sqrt (by cash)]; cash
    cash only [E]
  · intro j hj
    rw [mem_erase,mem_erase] at hj
    simp [atCol,hj.1,hj.2.1]

lemma log_velocity (hn : n ∉ K) (u t : ℝ) (v : Axis K) :
    (marker (stage hn v) (step u n v t).c).logm = t • velocity n v := by
  cases v
  case c i => exact log_mix hn u t i
  all_goals
    rw [stage, marker_straight, SPD.logm_diagE]
    simp [step,velocity, ← diagonal_smul]

def dot (A B : Matrix ι ι ℝ) : ℝ := ∑ i, ∑ j, A i j * B i j

lemma dot_symm (A B : Matrix ι ι ℝ) : dot A B = dot B A := by
  unfold dot
  focus_sum; intro i
  focus_sum; intro j
  rw [mul_comm]

lemma dot_cross (i j : ι) (A : Matrix ι ι ℝ) :
    dot (cross i j) A = 2*(A i j + A j i) := by
  simp [dot,cross,atCol,mul_add,add_mul,sum_add_distrib]

lemma dot_diag (x y : ι → ℝ) :
    dot (diagonal x) (diagonal y) = ∑ i, x i * y i := by
  simp [dot,diagonal_apply]

lemma diag_cross {i j : ι} (h : i ≠ j) (x : ι → ℝ) :
    dot (diagonal x) (cross i j) = 0 ∧ dot (cross i j) (diagonal x) = 0 := by
  rw [dot_symm,dot_cross]
  simp [h,h.symm]


lemma dot_velocity (hn : n ∉ K) (v w : Axis K) :
    vr v * vr w + dot (velocity n v) (velocity n w) / 2 = gram v w := by
  have off (i : K) := diag_cross (ki_ne hn i)
  cases v <;> cases w
  case c.c i j =>
    rw [gram,vr,vr,velocity,velocity,dot_cross]
    simp only [cross,Matrix.of_apply,atCol]
    by_cases h : i=j
    · subst j
      simp [ki_ne hn i,(ki_ne hn i).symm]
      cash
    have ne : i.val ≠ j.val := fun e => h (Subtype.ext e)
    simp [h,ne,ki_ne hn i,(ki_ne hn j).symm]
  all_goals
    simp only [vr,velocity,gram]
    first
    | rw [(off _ _).1]
    | rw [(off _ _).2]
    | rw [dot_diag]; simp only [vc]; rw [pick_pair hn]
    cash


lemma norm_velocity (hn : n ∉ K) (v : Axis K) :
    ‖velocity n v‖ ≤ 2 * (K.card+5 : ℝ) := by
  have sq : ‖velocity n v‖^2 = dot (velocity n v) (velocity n v) := by
    rw [SPD.frob_sq]; simp only [pow_two,dot]
  cash [dot_velocity hn v v,gram_bound v]

lemma log_expand (hn : n ∉ K) (v w : Axis K) (t t' : ℝ) :
    (t*vr v - t'*vr w)^2 + ‖t • velocity n v - t' • velocity n w‖^2 / 2 =
    t^2 * gram v v + t'^2 * gram w w - 2*t*t' * gram v w := by
  rw [← dot_velocity hn v v, ← dot_velocity hn w w, ← dot_velocity hn v w,
    SPD.frob_sq]
  unfold dot
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  atom_sum +square
  cash

end Camera

/-- Hypotheses on the macroscopic camera pulled back to panel charts. -/
structure Geometry (Y : Panel ι → Cell ι → X) : Prop where
  hub : ∀ p u, Y p (center u) = Y straight (center u)
  chart : ∀ p q r s,
    dist (Y p r) (Y q s) ^ 2 =
      (r.u - s.u)^2 + (r.v - s.v)^2 +
      (marker p r.c).dsq (marker q s.c) / 2

namespace Geometry
open Camera

variable {Y : Panel ι → Cell ι → X} (G : Geometry Y)

include G

lemma iso (p : Panel ι) (r s : Cell ι) :
    dist (Y p r) (Y p s) ^ 2 = sep r s := by
  rw [dist_comm,G.chart,marker,marker,SPD.dsq_flat]
  cash unfold [sep]

lemma tangent (K : Finset ι) (n : ι) (hn : n ∉ K) :
    ∃ C : ℝ, ∀ u τ : ℝ, 0 < τ → τ ≤ 1/16 →
      ∀ (v : Axis K) s (w : Axis K) s',
      τ^2 * sign s * sign s' * gram v w - C*τ^3 ≤
        br (Y straight (center u)) (ray Y hn u v (sign s * τ)) (ray Y hn u w (sign s' * τ)) := by
  let R : ℝ := 4 * (K.card + 5 : ℝ)
  refine ⟨5*R^2, ?_⟩
  intro u τ hτ hτ' v s w s'
  have speed (v : Axis K) t :
      dist (Y straight (center u)) (ray Y hn u v t) ^ 2 = t^2 * gram v v := by
    rw [ray, ← G.hub (stage hn v), G.iso, speed_step hn]
  let t := sign s * τ
  let t' := sign s' * τ
  have abs (s : Bool) : |sign s * τ| = τ := by cases s <;> rw [sign] <;> cash only [hτ]
  have abs1 (v : Axis K) (s : Bool) (i : ι) :
      |(step u n v (sign s*τ)).c i| ≤ 4*τ := by
    simp only [step]
    rw [abs_mul, abs]
    cash only [vc_bound n v i,hτ]
  have upper := marker_dsq (stage hn v) (stage hn w) _ _ hτ'
    (abs1 v s) (abs1 w s')
  rw [log_velocity,log_velocity] at upper
  have error : τ * ‖t • velocity n v - t' • velocity n w‖^2 ≤ R^2*τ^3 := by
    have tri := norm_sub_le (t • velocity n v) (t' • velocity n w)
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      (abs s : |t| = _),(abs s' : |t'| = _)] at tri
    have bd : ‖t • velocity n v - t' • velocity n w‖ ≤ R*τ := by
      cash only [tri,hτ,norm_velocity hn v,norm_velocity hn w]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) bd 2) hτ.le) ?_
    cash -zeta only
  rw [br,speed,speed, ray,ray,G.chart]
  dsimp only [t,t'] at error
  simp only [step] at upper ⊢
  cash (expand := 32) -zeta only
    [upper,error,log_expand hn v w (sign s*τ) (sign s'*τ)]

end Geometry
end OAI.NumberTheory.RankCircuits.MW.Tango
