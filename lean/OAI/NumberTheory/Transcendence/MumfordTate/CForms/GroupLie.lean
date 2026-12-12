module

public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.GroupJoint
public import OAI.NumberTheory.Transcendence.Groups.Lie.Defs
public import OAI.NumberTheory.Transcendence.Groups.Tangent.Scalar

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms

open Groups MixedTate.Modular.Weight Matrix Arith.Local Filter
open scoped ComplexConjugate

variable {J : Joint} {n : Type} [DecidableEq n] [Fintype n] {f g : Form}

namespace Joint
variable (J : Joint)

abbrev Lie := ZTangent (1 : J.G)

noncomputable def ht (z : ℂˣ) : J.G := J.h (z,1)

lemma ht_one : J.ht 1 = 1 := J.h_one

lemma regular_ht : Regular J.ht := J.regular_h.comp (regular_id.prodMk regular_const)
open ZTangent

def H : J.Lie := J.regular_ht.dmapTo J.ht_one unitsDir

lemma H_eval {A : J.G → ℂ} (ha : Regular A) :
    J.H.eval A = unitsDir.eval (fun z => A (J.ht z)) :=
  J.regular_ht.dmapTo_eval _ _ ha

lemma Lie_eq (X : J.Lie) {A B : J.G → ℂ} (ha : Regular A) (hb : Regular B)
    (e : ∀ g ∈ J.MT, A g = B g) : X.eval A = X.eval B :=
  X.eval_eq_of_local ha hb J.MT_open J.MT.one_mem (fun _ => e _)

end Joint

namespace Rep
variable (R : Rep J n)

def L : J.Lie →ₗ[ℂ] Matrix n n ℂ := ZTangent.derivMap _ R.a

lemma L_apply (X : J.Lie) (i j : n) :
    R.L X i j = X.eval (fun g => R.a g i j) :=
  X.deriv_matrix_apply R.reg _ _

lemma L_ad (g : J.G) (X : J.Lie) :
    R.L (tangentAd g X) = R.a g * R.L X * R.a g⁻¹ :=
  deriv_tangentAd R.reg.vMatrix g X

lemma L_ad' (g : J.G) (X : J.Lie) :
    R.L (tangentAd g X) * R.a g = R.a g * R.L X := by
  rw [R.L_ad, mul_assoc, R.inv_left, mul_one]

lemma L_bracket (X Y : J.Lie) :
    R.L (tangentBracket X Y) = R.L X * R.L Y - R.L Y * R.L X :=
  deriv_tangentBracket R.reg.vMatrix X Y
lemma L_trace (X : J.Lie) :
    X.eval (fun g => (R.a g).trace) = (R.L X).trace :=
  (X.dual_deriv R.reg.vMatrix (Matrix.traceLinearMap ..)).symm

def ent (i j : n) : Module.Dual ℂ J.Lie where
  toFun X := R.L X i j
  map_add' _ _ := by rw [_root_.map_add]; rfl
  map_smul' _ _ := by rw [_root_.map_smul]; rfl

end Rep

open ZTangent

namespace TateRep
variable (T : TateRep J)

def lam : Module.Dual ℂ J.Lie := T.ent () ()

lemma lam_apply (X : J.Lie) : T.lam X = T.L X () () := rfl

lemma lam_eval (X : J.Lie) : T.lam X = X.eval T.chi := T.L_apply ..

lemma lam_H : T.lam J.H = -1 := by
  rw [T.lam_eval, J.H_eval T.reg_chi]
  refine (unitsDir.eval_congr (g := fun z => z.val ^ (-1 : ℤ)) ?_).trans ?_
  · intro z
    rw [Joint.ht, ← J.th_one]
    exact (T.th ..).trans (by simp)
  · simp only [unitsDir_eval_zpow]; norm_num

lemma lam_ad (g : J.G) (X : J.Lie) : T.lam (tangentAd g X) = T.lam X := by
  have h := congrArg trace (T.L_ad g X)
  rw [trace_mul_cycle, T.inv_left, one_mul] at h
  simpa [trace, T.lam_apply] using h

lemma lam_bracket (X Y : J.Lie) : T.lam (tangentBracket X Y) = 0 := by
  rw [lam_apply, T.L_bracket]
  simp [mul_apply, mul_comm]

end TateRep
lemma Rep.L_det (R : Rep J (Fin 2)) (X : J.Lie) :
    X.eval (fun g => (R.a g).det) = (R.L X).trace := by
  have h := R.reg.matrix_apply
  simp_rw [det_fin_two]
  rw [X.eval_sub ((h ..).mul (h ..)) ((h ..).mul (h ..)),
    X.eval_mul (h ..) (h ..), X.eval_mul (h ..) (h ..)]
  simp [trace_fin_two, R.L_apply]

namespace Pack

variable (R : Pack J f)

lemma trace_L (T : TateRep J) (X : J.Lie) :
    (R.L X).trace = -(f.w * T.lam X) := by
  have h := J.Lie_eq X ((T.reg_chi.pow f.w).mul R.reg.matrix_det)
    regular_const (fun _ => R.det_eq T)
  rw [X.eval_mul (T.reg_chi.pow _) R.reg.matrix_det, R.L_det,
    X.eval_pow T.reg_chi, ← T.lam_eval, map_one, map_one, det_one, eval_const] at h
  simp only [one_pow, one_mul, mul_one] at h
  linear_combination h

lemma act_ht (z : ℂˣ) :
    R.a (J.ht z) = diagonal ![z.val ^ f.w, 1] := by simp [Joint.ht, R.hod]

lemma L_H : R.L J.H = diagonal ![(f.w : ℂ),0] := by
  ext i j
  rw [R.L_apply, J.H_eval (R.reg.matrix_apply ..)]
  simp_rw [R.act_ht]
  fin_cases i <;> fin_cases j <;> simp
  rw [unitsDir.eval_pow regular_units_val, unitsDir_eval]; simp

def b := R.ent 0 1
def d := R.ent 1 0
def e := R.ent 0 0 - R.ent 1 1

lemma b_apply (X : J.Lie) : R.b X = R.L X 0 1 := rfl
lemma d_apply (X : J.Lie) : R.d X = R.L X 1 0 := rfl
lemma e_apply (X : J.Lie) : R.e X = R.L X 0 0 - R.L X 1 1 := rfl

lemma b_H : R.b J.H = 0 := by rw [b_apply, R.L_H]; rfl
lemma d_H : R.d J.H = 0 := by rw [d_apply, R.L_H]; rfl
lemma e_H : R.e J.H = f.w := by simp [R.e_apply, R.L_H]

lemma b_ad_c (X : J.Lie) : R.b (tangentAd J.c X) = R.d X := by
  have h := congrArg (fun a : Mat => a 0 0) (R.L_ad' J.c X)
  simpa [R.swap, mul_apply, Fin.sum_univ_two, b_apply, d_apply] using h

lemma d_ad_c (X : J.Lie) : R.d (tangentAd J.c X) = R.b X := by
  have h := congrArg (fun a : Mat => a 1 1) (R.L_ad' J.c X)
  simpa [R.swap, mul_apply, Fin.sum_univ_two, b_apply, d_apply] using h

lemma e_bracket (X Y : J.Lie) :
    R.e (tangentBracket X Y) = 2 * (R.b X * R.d Y - R.b Y * R.d X) := by
  simp only [e_apply,b_apply,d_apply,R.L_bracket,Matrix.sub_apply,mul_apply,Fin.sum_univ_two]
  ring

lemma b_bracket (X Y : J.Lie) :
    R.b (tangentBracket X Y) = R.e X * R.b Y - R.e Y * R.b X := by
  simp only [b_apply,e_apply,R.L_bracket,Matrix.sub_apply,mul_apply,Fin.sum_univ_two]
  ring

lemma d_bracket (X Y : J.Lie) :
    R.d (tangentBracket X Y) = -R.e X * R.d Y + R.e Y * R.d X := by
  simp only [d_apply,e_apply,R.L_bracket,Matrix.sub_apply,mul_apply,Fin.sum_univ_two]
  ring

lemma e_bracket_H (X : J.Lie) : R.e (tangentBracket J.H X) = 0 := by
  simp [R.e_bracket, R.b_H, R.d_H]

lemma b_bracket_H (X : J.Lie) : R.b (tangentBracket J.H X) = f.w * R.b X := by
  simp [R.b_bracket, R.e_H, R.b_H]

lemma d_bracket_H (X : J.Lie) : R.d (tangentBracket J.H X) = -(f.w : ℂ) * R.d X := by
  simp [R.d_bracket, R.e_H, R.d_H]

lemma L_zero (T : TateRep J) {X : J.Lie} (h : T.lam X = 0) :
    R.L X = 0 ↔ R.e X = 0 ∧ R.b X = 0 ∧ R.d X = 0 := by
  rw [e_apply,b_apply,d_apply]
  constructor
  · intro e; simp [e]
  rintro ⟨e,b,d⟩
  have t := R.trace_L T X
  rw [trace_fin_two,h,mul_zero,neg_zero] at t
  ext i j
  rw [Matrix.zero_apply]
  have cases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases cases i with rfl|rfl <;> rcases cases j with rfl|rfl
  · linear_combination (t+e)/2
  · exact b
  · exact d
  · linear_combination (t-e)/2

namespace Mono
variable {R}

lemma b_zero (m : R.Mono) (X : J.Lie) : R.b X = 0 := by
  rw [b_apply, R.L_apply, J.Lie_eq X (R.reg.matrix_apply ..) regular_const
    (fun _ hg => (m.diag hg).1), eval_const]

lemma d_zero (m : R.Mono) (X : J.Lie) : R.d X = 0 := by rw [← R.b_ad_c, m.b_zero]

lemma L_diag (m : R.Mono) (X : J.Lie) : Diag (R.L X) :=
  ⟨m.b_zero X, m.d_zero X⟩

lemma e_ad (m : R.Mono) (g : J.G) (X : J.Lie) :
    R.e (tangentAd g X) = R.sign g * R.e X := by
  have e (i j : Fin 2) (ne : R.a g i j ≠ 0) : R.L (tangentAd g X) i i = R.L X j j := by
    apply mul_right_cancel₀ ne
    rw [← (m.L_diag _).entry, R.L_ad', mul_comm (R.L X ..)]
    fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, (m.L_diag X).1, (m.L_diag X).2]
  rw [R.e_apply, R.e_apply]
  rcases m g with d | a
  · obtain ⟨u,v⟩ := d.ne (R.det_ne _)
    rw [R.diag_iff.mp d, e _ _ u, e _ _ v, one_mul]
  · obtain ⟨u,v⟩ := a.ne (R.det_ne _)
    rw [R.sign_anti a, e _ _ u, e _ _ v, neg_one_mul, neg_sub]

lemma match_e {S : Pack J g} (m : R.Mono) (m' : S.Mono)
    (s : ∀ σ, R.sign (J.j σ) = S.sign (J.j σ))
    (T : TateRep J) (X : J.Lie) :
    g.w * R.e X = f.w * S.e X := by
  have hR := R.reg.matrix_apply 0 0
  have hS := S.reg.matrix_apply 0 0
  have h := J.Lie_eq X (hR.pow _) (hS.pow _) (fun _ => m.match00 m' s)
  rw [X.eval_pow hR, X.eval_pow hS, map_one, map_one,
    one_apply_eq, one_pow, one_pow, mul_one, mul_one,
    ← R.L_apply, ← S.L_apply] at h
  have t := R.trace_L T X
  have t' := S.trace_L T X
  rw [trace_fin_two] at t t'
  rw [e_apply,e_apply]
  linear_combination 2*h - (g.w : ℂ) * t + (f.w : ℂ) * t'

end Mono

lemma mono_of_b (h : ∀ X, R.b X = 0) : R.Mono := by
  intro g
  have diag : Diag (R.L (tangentAd g J.H)) := ⟨h _, (R.b_ad_c _).symm.trans (h _)⟩
  have row (i : Fin 2) (ne : R.a g i 0 ≠ 0) (ne' : R.a g i 1 ≠ 0) : False := by
    have e (j : Fin 2) (nz : R.a g i j ≠ 0) :
        R.L (tangentAd g J.H) i i = ![(f.w : ℂ), 0] j := by
      apply mul_right_cancel₀ nz
      rw [← diag.entry, R.L_ad', R.L_H, mul_diagonal, mul_comm]
    exact f.w_ne ((e _ ne).symm.trans (e _ ne'))
  have det := R.det_ne g
  rw [det_fin_two] at det
  by_cases z : R.a g 0 0 * R.a g 1 1 = 0
  · rw [z,zero_sub,neg_ne_zero,mul_ne_zero_iff] at det
    exact Or.inr ⟨by_contra fun h => row _ h det.1, by_contra (row _ det.2)⟩
  · obtain ⟨u,v⟩ := mul_ne_zero_iff.mp z
    exact Or.inl ⟨by_contra (row _ u), by_contra fun h => row _ h v⟩

lemma b_ne (h : ¬ R.Mono) : ∃ X, R.b X ≠ 0 :=
  not_forall.mp (mt R.mono_of_b h)

lemma d_ne (h : ¬ R.Mono) : ∃ X, R.d X ≠ 0 := by
  obtain ⟨X,hX⟩ := R.b_ne h
  exact ⟨_, (R.d_ad_c X).symm ▸ hX⟩

/-! ### Rigidity when infinitesimal diagonal difference agrees -/

variable (S : Pack J g)

lemma eq_w (h : R.e = S.e) : f.w = g.w :=
  Nat.cast_injective (R := ℂ) (by rw [← R.e_H, ← S.e_H, h])

lemma bd_eq (h : R.e = S.e) (X Y : J.Lie) :
    R.b X * R.d Y = S.b X * S.d Y := by
  have wedge (X Y) := DFunLike.congr_fun h (tangentBracket X Y)
  simp_rw [R.e_bracket,S.e_bracket] at wedge
  have a := wedge X Y
  have b := wedge (tangentBracket J.H X) Y
  rw [R.b_bracket_H,R.d_bracket_H,S.b_bracket_H,S.d_bracket_H,R.eq_w S h] at b
  apply mul_left_cancel₀ g.w_ne
  linear_combination (g.w : ℂ) * a/4 + b/4

lemma scale (hr : ¬ R.Mono) (h : R.e = S.e) :
    ∃ z : ℂ, z^2 = 1 ∧ (∀ X, S.b X = z * R.b X) ∧ (∀ X, S.d X = z * R.d X) := by
  have bb (X Y) : S.b X * S.b Y = R.b X * R.b Y := by
    simpa [R.d_ad_c,S.d_ad_c] using (R.bd_eq S h X (tangentAd J.c Y)).symm
  obtain ⟨Y,hY⟩ := R.b_ne hr
  have hy := left_ne_zero_of_mul (bb Y Y ▸ mul_ne_zero hY hY : S.b Y * S.b Y ≠ 0)
  have eqn (X) : S.b X = (R.b Y / S.b Y) * R.b X := by field_simp; rw [bb]; ring
  refine ⟨_, ?_, eqn, fun X => by rw [← S.b_ad_c, eqn, R.b_ad_c]⟩
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hy), sq, sq, bb]

lemma intertwiner (T : TateRep J) (hr : ¬ R.Mono) (h : R.e = S.e) :
    ∃ A : G2, ∀ X, S.L X * A.val = A.val * R.L X := by
  obtain ⟨z,z2,b,d⟩ := R.scale S hr h
  have zz : z * z = 1 := by rwa [sq] at z2
  let a : Mat := diagonal ![z,1]
  have aa : a*a = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a,mul_diagonal,zz]
  refine ⟨⟨a,a,aa,aa⟩, fun X => ?_⟩
  have t := (R.trace_L T X).trans (by rw [R.eq_w S h, ← S.trace_L T X])
  have e := DFunLike.congr_fun h X
  rw [trace_fin_two,trace_fin_two] at t
  rw [e_apply,e_apply] at e
  have u : R.L X 0 0 = S.L X 0 0 := by linear_combination (t+e)/2
  have v : R.L X 1 1 = S.L X 1 1 := by linear_combination (t-e)/2
  simp only [b_apply,d_apply] at b d
  change S.L X * diagonal _ = diagonal _ * R.L X
  ext i j
  rw [mul_diagonal,diagonal_mul,mul_comm]
  fin_cases i <;> fin_cases j <;> simp [u,v,b,d,← mul_assoc,zz]

lemma L_zero_of_eq (T : TateRep J) (hr : ¬ R.Mono) (h : R.e = S.e)
    {X : J.Lie} (z : R.L X = 0) : S.L X = 0 := by
  obtain ⟨A,e⟩ := R.intertwiner S T hr h
  rw [← mul_one (S.L X), ← A.mul_inv, ← mul_assoc, e, z, mul_zero, zero_mul]

lemma centralizer (hr : ¬ R.Mono) (a : Mat)
    (h : ∀ X, a * R.L X = R.L X * a) : a = a 0 0 • (1 : Mat) := by
  have e (i j) := congrArg (fun m : Mat => m i j) (h J.H)
  simp only [R.L_H,mul_diagonal,diagonal_mul] at e
  have hw : (f.n : ℂ) + 1 ≠ 0 := by simpa using f.w_ne
  have u : a 0 1 = 0 := by simpa [hw] using (e 0 1).symm
  have v : a 1 0 = 0 := by simpa [hw] using e 1 0
  obtain ⟨X,hX⟩ := R.b_ne hr
  have s := congrArg (fun m : Mat => m 0 1) (h X)
  simp [mul_apply,Fin.sum_univ_two,u] at s
  rw [mul_comm (R.L X ..)] at s
  rw [b_apply] at hX
  have eq := mul_right_cancel₀ hX s
  ext i j
  fin_cases i <;> fin_cases j <;> simp [u,v,eq]

lemma character (T : TateRep J) (hr : ¬ R.Mono) (h : R.e = S.e) :
    ∃ φ : J.G →* ℂ, Regular φ ∧
      ∀ x, (S.a x).trace = φ x * (R.a x).trace := by
  obtain ⟨A,ha⟩ := R.intertwiner S T hr h
  have ha' (X) : (A⁻¹).val * S.L X = R.L X * (A⁻¹).val := by
    rw [← mul_one (S.L X), ← A.mul_inv, ← mul_assoc (S.L X), ha]
    simp [← mul_assoc]
  let r (x : J.G) := R.a x⁻¹ * ((A⁻¹).val * (S.a x * A.val))
  let p (x : J.G) := r x 0 0
  have ratio (x : J.G) : r x = p x • (1 : Mat) := by
    refine R.centralizer hr _ (fun X => ?_)
    have h₁ : (S.a x * A.val) * R.L X =
        S.L (tangentAd x X) * (S.a x * A.val) := by
      rw [mul_assoc, ← ha, ← mul_assoc, ← S.L_ad', mul_assoc]
    dsimp only [r]
    rw [mul_assoc, mul_assoc, h₁, ← mul_assoc (A⁻¹).val, ha', R.L_ad]
    simp only [← mul_assoc, R.inv_left, one_mul]
  let b (x : J.G) := (A⁻¹).val * (S.a x * A.val)
  have bx (x : J.G) : b x = p x • R.a x := by
    calc
      _ = R.a x * r x := by dsimp only [r,b]; rw [← mul_assoc (R.a x),R.inv_right,one_mul]
      _ = _ := by rw [ratio,mul_smul_comm,mul_one]
  have mul (x y : J.G) : p (x*y) = p x * p y := by
    have eq : b (x*y) = b x * b y := by
      dsimp only [b]
      rw [map_mul]; simp [mul_assoc]
    rw [bx,bx,bx,smul_mul_smul_comm,← map_mul] at eq
    exact smul_left_injective ℂ
      (fun z => R.det_ne _ (by rw [z,det_zero])) eq
  have one : p 1 = 1 := by simp [p,r]
  refine ⟨⟨⟨p,one⟩,mul⟩, ?_, fun x => ?_⟩
  · exact ((R.reg.comp regular_id.inv).matrix_mul
      (regular_const.matrix_mul (S.reg.matrix_mul regular_const))).matrix_apply ..
  · change _ = p x * _
    rw [← smul_eq_mul, ← trace_smul, ← bx]
    dsimp only [b]
    rw [← mul_assoc,trace_mul_cycle,A.mul_inv,one_mul]

/-! ### Trace techniques -/

end Pack

namespace Rep

variable (R : Rep J n)

lemma reg_trace : Regular (fun x => (R.a x).trace) :=
  vRegular_complex.mp (R.reg.vMatrix.map (Matrix.traceLinearMap ..))

lemma eval_trace_mul (x : J.G) (X : J.Lie) :
    X.eval (fun y => (R.a (x*y)).trace) = (R.a x * R.L X).trace := by
  simp_rw [map_mul]
  rw [show R.L X = X.deriv R.a from rfl, ← X.deriv_const_mul R.reg.vMatrix]
  exact (X.dual_deriv (vRegular_const.mul R.reg.vMatrix) (Matrix.traceLinearMap ..)).symm

lemma powered_trace (S : Rep J n) {N : ℕ} (nz : 0 < N)
    (p : ∀ y, (R.a y).trace^N = (S.a y).trace^N)
    (x : J.G) (t : (R.a x).trace = (S.a x).trace) (ne : (R.a x).trace ≠ 0)
    (X : J.Lie) :
    (R.a x * R.L X).trace = (S.a x * S.L X).trace := by
  have er : Regular (fun y : J.G => x*y) := regular_const.mul regular_id
  have h := X.eval_congr (fun y => p (x*y))
  rw [X.eval_pow (R.reg_trace.comp' er), X.eval_pow (S.reg_trace.comp' er),
    R.eval_trace_mul, S.eval_trace_mul, mul_one, ← t] at h
  exact mul_right_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr nz.ne') (pow_ne_zero _ ne)) h

end Rep

def two : ℂˣ := Units.mk0 2 (by norm_num)

def alpha (f : Form) : ℂ := two.val ^ f.w

lemma alpha_ne (f : Form) : alpha f ≠ 1 ∧ alpha f + 1 ≠ 0 := by
  have h : (1 : ℝ) < 2 ^ f.w := one_lt_pow₀ (by norm_num) f.w_pos.ne'
  have h' : (0 : ℝ) < 2 ^ f.w + 1 := add_pos (zero_lt_one.trans h) zero_lt_one
  change (2 : ℂ)^f.w ≠ 1 ∧ (2 : ℂ)^f.w + 1 ≠ 0
  exact_mod_cast And.intro h.ne' h'.ne'

namespace Pack

variable (R : Pack J f)

lemma trace_ht : (R.a (J.ht two)).trace = alpha f + 1 := by
  rw [R.act_ht, trace_fin_two]; rfl

lemma trace_ht_ne : (R.a (J.ht two)).trace ≠ 0 := R.trace_ht ▸ (alpha_ne f).2

lemma anti_of_two (b : Mat) (h : b.trace = 0)
    (k : (R.a (J.ht two) * b).trace = 0) : Anti b := by
  rw [trace_fin_two] at h
  rw [R.act_ht,trace_fin_two,diagonal_mul,diagonal_mul] at k
  change alpha f * b 0 0 + 1 * b 1 1 = 0 at k
  have z : b 0 0 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (alpha_ne f).1)
    linear_combination k-h
  rw [z,zero_add] at h
  exact ⟨z,h⟩

lemma powered (S : Pack J g) {N : ℕ} (nz : 0 < N)
    (p : ∀ y, (R.a y).trace^N = (S.a y).trace^N) : R.e = S.e := by
  have t (X : J.Lie) : (R.L X).trace = (S.L X).trace := by
    simpa using R.powered_trace S.toRep nz p 1 (by simp) (by simp) X
  have w : f.w = g.w := by
    apply Nat.cast_injective (R := ℂ)
    simpa [R.L_H,S.L_H,trace_fin_two] using t J.H
  have ht : R.a (J.ht two) = S.a (J.ht two) := by rw [R.act_ht,S.act_ht,w]
  refine DFunLike.ext _ _ fun X => ?_
  have h := R.powered_trace S.toRep nz p _ (congrArg trace ht) R.trace_ht_ne X
  rw [← ht] at h
  obtain ⟨a,b⟩ := R.anti_of_two (R.L X - S.L X)
    (by rw [trace_sub,t,sub_self]) (by rw [mul_sub,trace_sub,h,sub_self])
  rw [Matrix.sub_apply,sub_eq_zero] at a b
  rw [R.e_apply,S.e_apply,a,b]

lemma detects {b : Mat} (h : ∀ x, (R.a x * b).trace = 0) : b = 0 := by
  obtain ⟨u,v⟩ := R.anti_of_two b (by simpa using h 1) (h _)
  obtain ⟨u',v'⟩ := R.anti_of_two _ (h J.c) (by rw [← mul_assoc,← map_mul]; exact h _)
  simp [R.swap,mul_apply,Fin.sum_univ_two] at u' v'
  ext i j; fin_cases i <;> fin_cases j <;> assumption

lemma span (P : Submodule ℂ Mat) (h : ∀ x, R.a x ∈ P) : P = ⊤ := by
  let B : Mat →ₗ[ℂ] Module.Dual ℂ P :=
    { toFun := fun b =>
        { toFun := fun a => (a.val * b).trace
          map_add' := by simp [add_mul]
          map_smul' := by simp }
      map_add' := by intros; ext; exact (by simp [mul_add])
      map_smul' := by intros; ext; exact (by simp) }
  have inj : Function.Injective B := (injective_iff_map_eq_zero B).mpr fun b hb =>
    R.detects fun x => DFunLike.congr_fun hb ⟨_,h x⟩
  refine Submodule.eq_top_of_finrank_eq (P.finrank_le.antisymm ?_)
  simpa using LinearMap.finrank_le_finrank_of_injective inj

end Pack

def Rep.probe (S : Rep J (Fin 2)) : Mat →ₗ[ℂ] (J.G → ℂ) where
  toFun b x := (S.a x * b).trace
  map_add' := by intros; ext; simp [mul_add]
  map_smul' := by intros; ext; simp

lemma Pack.ker_eq (R : Pack J f) (S : Rep J (Fin 2))
    (t : ∀ x, (R.a x).trace = (S.a x).trace)
    (X : J.Lie) : R.L X = 0 ↔ S.L X = 0 := by
  have inj : Function.Injective R.probe :=
    (injective_iff_map_eq_zero _).mpr fun _ h => R.detects (congrFun h)
  obtain ⟨p,hp⟩ := R.probe.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have hp' (a) : p (R.probe a) = a := DFunLike.congr_fun hp a
  let F := p.comp S.probe
  have i : Function.Injective F := by
    rw [LinearMap.injective_iff_surjective,← LinearMap.range_eq_top]
    refine R.span _ (fun x => ⟨S.a x, ?_⟩)
    have e : S.probe (S.a x) = R.probe (R.a x) :=
      funext fun y => by
        change (S.a y * _).trace = (R.a y * _).trace
        rw [← map_mul, ← map_mul, t]
    exact (congrArg p e).trans (hp' _)
  have e : R.probe (R.L X) = S.probe (S.L X) := funext fun x => by
    change (R.a x * _).trace = (S.a x * _).trace
    rw [← R.eval_trace_mul, ← S.eval_trace_mul]
    exact X.eval_congr fun y => t _
  rw [← hp' (R.L X), e]
  exact map_eq_zero_iff F i

/-! ### Lower bound for rank -/

namespace Rank

open Function (Injective Surjective)

/-- Distinct horns can be isolated by combinations of operators,
even if the operators aren't linear or don't commute. -/
lemma isolate {V W I : Type} [AddCommGroup V] [Module ℂ V] [Finite I]
    (l : I → Module.Dual ℂ V) (nz : ∀ i, ∃ x, l i x ≠ 0)
    (op : W → V → V) (eig : I → W → ℂ) (inj : Injective eig)
    (h : ∀ i w x, l i (op w x) = eig i w * l i x)
    (z : I → ℂ) : ∃ x, ∀ i, l i x = z i := by
  classical
  have := Fintype.ofFinite I
  have aux (i : I) (s : Finset I) (hi : i ∉ s) :
      ∃ x, l i x ≠ 0 ∧ ∀ j ∈ s, l j x = 0 := by
    induction s using Finset.induction_on with
    | empty => simpa using nz i
    | @insert j s _ ih =>
      rw [Finset.mem_insert,not_or] at hi
      obtain ⟨x,n,e⟩ := ih hi.2
      obtain ⟨w,hw⟩ := Function.ne_iff.mp (inj.ne hi.1)
      refine ⟨op w x - eig j w • x, ?_, ?_⟩
      · rw [map_sub,map_smul,h,smul_eq_mul,← sub_mul]
        exact mul_ne_zero (sub_ne_zero.mpr hw) n
      · intro k hk
        rw [map_sub,map_smul,h,smul_eq_mul]
        rcases Finset.mem_insert.mp hk with rfl|hk
        · rw [sub_self]
        · rw [e k hk,mul_zero,mul_zero,sub_self]
  choose x n e using fun i => aux i (Finset.univ.erase i) (by simp)
  refine ⟨∑ i, (z i / l i (x i)) • x i, fun i => ?_⟩
  rw [map_sum, Finset.sum_eq_single i]
  · rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ (n i)]
  · intro j _ ne
    rw [map_smul,e j i (by simp [ne.symm]),smul_zero]
  · simp

variable {m n' : Type}

structure Single (J : Joint) where
  f : Form
  p : Pack J f

variable (T : TateRep J) (M : m → Single J) (N : n' → Single J)

/-- Monomial recordings, and Tate. -/
def cm (i : Option m) : Module.Dual ℂ J.Lie :=
  i.elim T.lam (fun j => (M j).p.e)

/-- Non-monomial diagonal recordings. -/
def dia (i : n') := (N i).p.e

/-- Non-monomial off-diagonal recordings. -/
def off (i : n' ⊕ n') :=
  i.elim (fun j => (N j).p.b) (fun j => (N j).p.d)

def record :
    J.Lie →ₗ[ℂ] ((Option m → ℂ) × (n' → ℂ) × ((n' ⊕ n') → ℂ)) :=
  (LinearMap.pi (cm T M)).prod ((LinearMap.pi (dia N)).prod (LinearMap.pi (off N)))

structure ForM : Prop where
  mono (i) : (M i).p.Mono
  inj : Injective fun i => (M i).p.sign

structure ForN : Prop where
  non (i) : ¬ (N i).p.Mono
  inj : Injective (dia N)

variable {M N}

lemma cm_surj [Finite m] (h : ForM M) (z : Option m → ℂ) :
    ∃ X, ∀ i, cm T M i X = z i := by
  have ne (i) : (M i).p.sign ≠ fun _ => 1 := by
    intro e
    have hh := congrFun e J.c
    rw [Pack.sign_c] at hh
    norm_num at hh
  refine isolate _ ?_ (fun x => tangentAd x)
    (fun i => i.elim (fun _ => 1) (fun j => (M j).p.sign)) ?_ ?_ z
  · rintro (_|i) <;> use J.H
    · change T.lam J.H ≠ _
      rw [T.lam_H,neg_ne_zero]
      exact one_ne_zero
    · exact (M i).p.e_H ▸ (M i).f.w_ne
  · rintro (_|i) (_|j) e
    · rfl
    · exact (ne j e.symm).elim
    · exact (ne i e).elim
    · exact congrArg some (h.inj e)
  · rintro (_|i) g X
    · simpa [cm] using T.lam_ad g X
    · exact (h.mono i).e_ad ..

lemma cm_bracket (h : ForM M) (i : Option m) (X Y : J.Lie) :
    cm T M i (tangentBracket X Y) = 0 := by
  cases i with
  | none => exact T.lam_bracket ..
  | some i => simp [cm, Pack.e_bracket, (h.mono i).b_zero]

def op (Z : Option J.Lie) (X : J.Lie) :=
  (Z.elim id tangentBracket) (tangentBracket J.H X)

variable (N) in
def eig (i : n' ⊕ n') : Option J.Lie → ℂ
  | none => i.elim (fun j => ((N j).f.w : ℂ)) (fun j => -((N j).f.w : ℂ))
  | some Z =>
    let j := i.elim id id
    dia N j Z * (N j).f.w

lemma off_op (i : n' ⊕ n') (Z : Option J.Lie) (X : J.Lie) :
    off N i (op Z X) = eig N i Z * off N i X := by
  cases Z with
  | none =>
    cases i with
    | inl i => exact (N i).p.b_bracket_H X
    | inr i => exact (N i).p.d_bracket_H X
  | some Z =>
    cases i <;> simp only [off,op,eig,dia,Sum.elim_inl,Sum.elim_inr,Option.elim_some,id_eq]
    · rw [Pack.b_bracket,Pack.b_bracket_H,Pack.e_bracket_H,zero_mul,sub_zero,mul_assoc]
    · rw [Pack.d_bracket,Pack.d_bracket_H,Pack.e_bracket_H]; ring

lemma eig_inj (h : ForN N) : Injective (eig N) := by
  have ne (i j) : ((N i).f.w : ℂ) ≠ -((N j).f.w : ℂ) := fun e =>
    (Nat.cast_ne_zero (R := ℂ)).mpr (add_pos (N i).f.w_pos (N j).f.w_pos).ne'
      (by rw [Nat.cast_add,e,neg_add_cancel])
  have eq (i j) (w : ((N i).f.w : ℂ) = (N j).f.w)
      (e : ∀ Z, dia N i Z * (N i).f.w = dia N j Z * (N j).f.w) : i = j :=
    h.inj (DFunLike.ext _ _ fun Z =>
      mul_right_cancel₀ (N i).f.w_ne (by rw [e,w]))
  rintro (i|i) (j|j) e
  · exact congrArg Sum.inl (eq _ _ (congrFun e none) (fun Z => congrFun e (some Z)))
  · exact (ne i j (congrFun e none)).elim
  · exact (ne j i (congrFun e.symm none)).elim
  · exact congrArg Sum.inr (eq _ _ (neg_inj.mp (congrFun e none)) (fun Z => congrFun e (some Z)))

lemma off_surj [Finite n'] (h : ForN N) (z : n' ⊕ n' → ℂ) :
    ∃ X, ∀ i, off N i (tangentBracket J.H X) = z i := by
  have nz : ∀ i, ∃ X, off N i X ≠ 0 := by
    rintro (i|i)
    · exact (N i).p.b_ne (h.non i)
    · exact (N i).p.d_ne (h.non i)
  obtain ⟨X,hX⟩ := isolate _ nz op _ (eig_inj h) off_op (fun i => z i / eig N i none)
  refine ⟨X, fun i => (off_op i none X).trans ?_⟩
  rw [hX,mul_div_cancel₀]
  rcases i with i|i
  · exact (N i).f.w_ne
  · exact neg_ne_zero.mpr (N i).f.w_ne

lemma dia_surj [Finite n'] (h : ForN N) (z : n' → ℂ) :
    ∃ X Y, ∀ i, dia N i (tangentBracket X Y) = z i := by
  obtain ⟨X,hX⟩ := off_surj h (Sum.elim (fun i => z i / 2) (fun _ => 0))
  obtain ⟨Y,hY⟩ := off_surj h (fun _ => 1)
  refine ⟨tangentBracket J.H X, tangentBracket J.H Y, fun i => ?_⟩
  have u := hX (.inl i)
  have v := hX (.inr i)
  have w := hY (.inr i)
  simp only [off,Sum.elim_inl,Sum.elim_inr] at u v w
  rw [dia,Pack.e_bracket,u,v,w]
  ring

lemma record_surj [Finite m] [Finite n'] (hm : ForM M) (hn : ForN N) :
    Surjective (record T M N) := by
  rintro ⟨a,b,c⟩
  obtain ⟨X,u⟩ := cm_surj T hm a
  obtain ⟨Y,Y',v⟩ := dia_surj hn (fun i => b i - dia N i X)
  let Z := X + tangentBracket Y Y'
  obtain ⟨W,w⟩ := off_surj hn (fun i => c i - off N i Z)
  let S := Z + tangentBracket J.H W
  refine ⟨S, Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))⟩
  · change cm T M i S = a i
    simp [S,Z,cm_bracket T hm,u]
  · change dia N i S = b i
    have e : dia N i (tangentBracket J.H W) = 0 := (N i).p.e_bracket_H W
    simp [S,Z,v,e]
  · change off N i S = c i
    simp [S,w]

variable (N) in
lemma record_zero (h : ForM M) (X : J.Lie) :
    record T M N X = 0 ↔
      T.lam X = 0 ∧ (∀ i, (M i).p.L X = 0) ∧ ∀ i, (N i).p.L X = 0 := by
  change ((fun i => cm T M i X), (fun i => dia N i X), (fun i => off N i X)) =
    (0, 0, 0) ↔ _
  simp only [Prod.mk.injEq,funext_iff,Pi.zero_apply,Option.forall,Sum.forall,
    cm,Option.elim_none,Option.elim_some,dia,off,Sum.elim_inl,Sum.elim_inr]
  rw [and_assoc,and_congr_right_iff]
  intro z
  simp [Pack.L_zero _ T z, fun i => (h.mono i).b_zero, fun i => (h.mono i).d_zero, forall_and]

lemma record_rank [Finite m] [Finite n'] (hm : ForM M) (hn : ForN N) :
    Module.finrank ℂ (record T M N).range = 1 + 3 * Nat.card n' + Nat.card m := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n'
  rw [LinearMap.range_eq_top.mpr (record_surj T hm hn)]
  simp [Module.finrank_prod, Nat.card_eq_fintype_card]
  omega

end Rank

end OAI.NumberTheory.Transcendence.MumfordTate.CForms
