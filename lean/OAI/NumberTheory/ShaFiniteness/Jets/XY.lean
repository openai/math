module

public import OAI.NumberTheory.ShaFiniteness.Jets.RiemannRoch
public import OAI.NumberTheory.ShaFiniteness.Jets.Pullback

/-!
# Coordinates and generation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.FF

open OAI.NumberTheory.RankCircuits.EC Filter Divisor

variable {E : Geo} {P Q : Pt}

def x (E : Geo) : FF E :=
  ofEll (eventually_cofinite_ne 0) (E.T.ell_x (fun _ h => h))

def y (E : Geo) : FF E :=
  ofEll (eventually_cofinite_ne 0) (E.T.ell_y (fun _ h => h))

lemma x_regular (h : P ≠ 0) : (x E).Reg P ∧ (x E).eval P = E.T.x P :=
  eval_ell (eventually_cofinite_ne 0) (E.T.ell_x (fun _ h => h)) rfl h

lemma y_regular (h : P ≠ 0) : (y E).Reg P ∧ (y E).eval P = E.T.y P :=
  eval_ell (eventually_cofinite_ne 0) (E.T.ell_y (fun _ h => h)) rfl h

lemma reg_x (h : P ≠ 0) : (x E).Reg P := (x_regular h).1
lemma reg_y (h : P ≠ 0) : (y E).Reg P := (y_regular h).1

lemma realizes_sigma (E : Geo) : Realizes E 1 0 E.T.sigma (atom 0) := by
  simpa [show E.T.psi 0 = E.T.sigma from funext fun _ => by simp] using Realizes.psi E 0

lemma realizes_sigma_pow (E : Geo) (n : ℕ) :
    Realizes E n 0 (fun z => E.T.sigma z ^ n) (n • atom 0) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, pow_zero, zero_smul]
    exact Realizes.degree_zero (E.T.sec_const 1) (fun h => one_ne_zero (congrFun h 0))
  | succ n ih =>
    simpa [pow_succ, succ_nsmul] using ih.mul (realizes_sigma E)

lemma jump_sigma_frac (n : ℕ) {m : Z → ℂ} (hm : E.T.Sec n 0 m) (h0 : m 0 ≠ 0)
    {f : FF E} (hf : ∀ z, pr z ≠ 0 → m z = E.T.sigma z ^ n * f.eval (pr z)) :
    f.Jump 0 (-n) := by
  have hs := realizes_sigma_pow E n
  have he : ∀ᶠ z in generic, f.eval (pr z) = m z / E.T.sigma z ^ n := by
    filter_upwards [OAI.NumberTheory.RankCircuits.EC.generic_ne 0] with z hz
    rw [hf z hz]; simp [hz]
  rw [Jump, ← map_zero pr, ratio_ord hm hs.sec he,
    (Realizes.order_zero_iff hm 0).mpr h0, hs.order]
  simp

lemma jump_x (E : Geo) : (x E).Jump 0 (-2) :=
  jump_sigma_frac 2 E.T.sec_X (by simp)
    (fun z hz => by rw [E.T.X_of_ne hz, (x_regular hz).2])

lemma jump_y (E : Geo) : (y E).Jump 0 (-3) :=
  jump_sigma_frac 3 E.T.sec_Y (by simp)
    (fun z hz => by rw [E.T.Y_of_ne hz, (y_regular hz).2])

@[simp] lemma eval_x (E : Geo) (P) : (x E).eval P = E.T.x P := by
  by_cases h : P = 0
  · rw [h, eval_pole (mt (jump_x E).van_iff.mp (by decide)), E.T.x_zero]
  exact (x_regular h).2

@[simp] lemma eval_y (E : Geo) (P) : (y E).eval P = E.T.y P := by
  by_cases h : P = 0
  · rw [h, eval_pole (mt (jump_y E).van_iff.mp (by decide)), E.T.y_zero]
  exact (y_regular h).2

@[simp] lemma reflect_x (E : Geo) : reflect (x E) = x E := by apply ext_eval; simp

@[simp] lemma reflect_y (E : Geo) : reflect (y E) = -y E := by apply ext_eval; simp

lemma fits_atom {f : FF E} {n : ℕ} (hp : f.Van P (-n))
    (h : ∀ Q, Q ≠ P → f.Reg Q) : f.Fits (n • atom P) := by
  intro Q
  by_cases he : Q = P
  · simpa [he] using hp
  exact (h Q he).mono (by simp [he])

lemma fits_x (E : Geo) : (x E).Fits ((2:ℕ) • atom 0) :=
  fits_atom (jump_x E).van (fun _ => reg_x)

lemma fits_y (E : Geo) : (y E).Fits ((3:ℕ) • atom 0) :=
  fits_atom (jump_y E).van (fun _ => reg_y)

lemma jump_dx (E : Geo) (h : P+P ≠ 0) :
    (x E - constant (E.T.x P)).Jump P 1 := by
  have hp : P ≠ 0 := by rintro rfl; simp at h
  let f := x E - constant (E.T.x P)
  have h0 : f.Jump 0 (-2) := by
    unfold f
    rw [sub_eq_add_neg]
    exact (jump_x E).add ((reg_constant ..).neg.mono (by decide))
  have hf := fits_atom (n := 2) h0.van (fun Q hQ => (reg_x hQ).sub (reg_constant ..))
  have hv : f.Van P 1 := by simpa [f] using (reg_x (E := E) hp).peel
  apply hv.jump_of_not
  intro hbad
  have hk : f.Fits ((2:ℕ) • atom 0 - atom P - atom P) := by
    rw [fits_sub_atom, fits_sub_atom]
    exact ⟨⟨hf, by simpa [hp]⟩, by simpa [hp]⟩
  exact h0.ne (hk.zero_of_abel (by simp) (by
    simp; rwa [sub_eq_add_neg, ← neg_add, neg_eq_zero]))

/-- Fixed parameter at the origin. -/
def u (E : Geo) : FF E := x E / y E

lemma jump_u (E : Geo) : (u E).Jump 0 1 :=
  (jump_x E).div (jump_y E)

lemma reg_u (E : Geo) : (u E).Reg 0 := (jump_u E).van.reg (by decide)

@[simp] lemma reflect_u (E : Geo) : reflect (u E) = -u E := by
  simp [u, div_neg]

/-- The parameter, centered at a point P. -/
def param (E : Geo) (P) := shift (-P) (u E)

lemma jump_param (E : Geo) (P) : (param E P).Jump P 1 := by simp [param, jump_u]

lemma reg_param (E : Geo) (P) : (param E P).Reg P := (jump_param E P).van.reg (by decide)

@[simp] lemma param_zero (E : Geo) : param E 0 = u E := by simp [param]

@[simp] lemma shift_param (E : Geo) (P Q) : shift Q (param E P) = param E (P-Q) := by
  simp [param, shift_shift, sub_eq_add_neg]

/-- A function with pole only at zero and of exact order n (for n ≥ 2).
We include n=1 (which may have other poles) to simplify estimates. -/
def pole (E : Geo) : ℕ → FF E
  | 0 => 1
  | 1 => (u E)⁻¹
  | n+2 => x E * pole E n

lemma pole_two (E : Geo) : pole E 2 = x E := by rw [pole, pole, mul_one]

lemma pole_three (E : Geo) : pole E 3 = y E := by
  rw [pole, pole, u, inv_div, mul_div_cancel₀ _ (jump_x E).ne]

lemma jump_pole (E : Geo) (n) : (pole E n).Jump 0 (-n : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [pole] using (jump_one (E := E) 0)
  | one => rw [pole]; exact (jump_u E).inv
  | more n ih _ => rw [pole]; exact ((jump_x E).mul ih).congr (by omega)

lemma reg_pole (E : Geo) {n} (hn : 2 ≤ n) (hp : P ≠ 0) : (pole E n).Reg P := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction n using Nat.twoStepInduction with
  | zero => rw [pole_two]; exact reg_x hp
  | one => rw [pole_three]; exact reg_y hp
  | more n ih _ => rw [pole]; exact (reg_x hp).times ih

lemma pole_ratio (E : Geo) (n) :
    pole E (n+1) = (u E)⁻¹ * pole E n ∨
    pole E (n+1) = (x E * u E) * pole E n := by
  induction n using Nat.twoStepInduction with
  | zero => left; simp [pole]
  | one => right; rw [pole_two, pole, mul_inv_cancel_right₀ (jump_u E).ne]
  | more n ih _ =>
    rw [show n+2+1 = n+1+2 by omega, pole, show pole E (n+2) = x E * pole E n by rw [pole]]
    rcases ih with h | h
    · left; rw [h]; ring
    · right; rw [h]; ring

lemma fits_simple_eq_constant {f : FF E} (hf : f.Fits (atom P)) (Q) :
    f = constant (f.eval Q) := by
  -- Evaluate at R ≠ P, subtract, and use Abel.
  obtain ⟨R,hR⟩ := exists_ne P
  have hreg := hf.reg (atom_ne hR)
  let c := f.eval R
  have hc : (constant (E := E) c).Fits (atom P) :=
    fun T => (reg_constant ..).mono (neg_nonpos.mpr (atom_nonneg P T))
  have h : (f - constant c).Fits (atom P - atom R) :=
    fits_sub_atom.mpr ⟨hf.sub hc, by simpa [hR, c] using hreg.peel⟩
  have he := sub_eq_zero.mp (h.zero_of_abel (by simp) (by simp [sub_ne_zero, hR.symm]))
  rw [he, eval_constant]

section Generation

variable {f g : FF E} {a : Pt} {S : FF E → Prop}
variable (hc : ∀ c : ℂ, S (constant c))
variable (hx : S (shift a (x E))) (hy : S (shift a (y E)))
variable (hadd : ∀ f g, S f → S g → S (f+g)) (hmul : ∀ f g, S f → S g → S (f*g))
include hc hx hy hadd hmul

lemma gen_pole (n : ℕ) (hf : f.Fits (n • atom (-a))) : S f := by
  have hpole (m) : S (shift a (pole E (m+2))) := by
    induction m using Nat.twoStepInduction with
    | zero => rw [pole_two]; exact hx
    | one => rw [pole_three]; exact hy
    | more m ih _ => rw [pole, map_mul]; exact hmul _ _ hx ih
  induction n generalizing f with
  | zero =>
    have he := hf.mono (show _ ≤ atom (-a) by simpa using atom_nonneg (-a))
    rw [fits_simple_eq_constant he 0]
    exact hc _
  | succ n ih =>
    cases n with
    | zero =>
      simp at hf
      rw [fits_simple_eq_constant hf 0]
      exact hc _
    | succ n =>
      let g := shift a (pole E (n+2))
      let c := (f/g).eval (-a)
      have hj : g.Jump (-a) (-((n+2) • atom (-a)) (-a)) := by
        simpa [g] using jump_pole E (n+2)
      have hg : g.Fits ((n+2) • atom (-a)) := by
        intro Q
        by_cases hQ : Q = -a
        · subst Q; exact hj.van
        have hr : g.Reg Q := (reg_shift ..).mpr
          (reg_pole E (by omega) (by rwa [Ne, ← eq_neg_iff_add_eq_zero]))
        exact hr.mono (by simp [hQ])
      have hk : (f - c • g).Fits ((n+2) • atom (-a) - atom (-a)) := by
        rw [fits_sub_atom]
        exact ⟨hf.sub (hg.smul c), (hf _).cancel_jump hj⟩
      rw [show (n+2) • atom (-a) = (n+1) • atom (-a) + atom (-a) from succ_nsmul ..,
        add_sub_cancel_right] at hk
      simpa using hadd _ _ (ih hk) (show S (c • g) by
        rw [smul_def]; exact hmul _ _ (hc _) (hpole n))

lemma gen_regular (hne : P+a ≠ 0)
    (hdiv : ∀ f g, S f → S g → g.Jump P 0 → S (f/g))
    (hf : f.Reg P) : S f := by
  by_cases hz : f = 0
  · simpa [hz] using hc 0
  obtain ⟨D,hD⟩ := exists_div hz
  have hF : f.Fits D⁻ := hD.fits.mono (by intro Q; simp)
  let n := (degree D⁻).toNat + 2
  let A := n • atom (-a)
  have hd : 1 < degree (A - D⁻) := by simp [A,n]; omega
  obtain ⟨g,hg,hj⟩ := fits_jump_exists E P (D := A - D⁻)
    (by omega) (by intro h; omega)
  have hj0 : g.Jump P 0 := by
    have := (hD P).van_iff.mp hf
    have hP : P ≠ -a := by rwa [Ne, eq_neg_iff_add_eq_zero]
    exact hj.congr (by simp [A,hP,this])
  have hs : S g := gen_pole hc hx hy hadd hmul n
    (hg.mono (sub_le_self _ (negPart_nonneg D)))
  have hs' : S (f*g) := gen_pole hc hx hy hadd hmul n
    ((hF.mul hg).mono (by rw [add_sub_cancel]))
  simpa [hj0.ne] using hdiv _ _ hs' hs hj0

end Generation

end OAI.NumberTheory.ShaFiniteness.Jets.FF
