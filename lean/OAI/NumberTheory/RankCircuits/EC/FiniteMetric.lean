module
public import OAI.NumberTheory.RankCircuits.EC.MetricAt
public import OAI.NumberTheory.RankCircuits.EC.Good

/-!
# Finite metric construction

A raw metric uses the distance `rho` at zero. The corresponding
parallelogram inequality is the assertion that the chordal distance
of abscissas is dominated by the product of the two distances on the
curve. Doubling is controlled also from below.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Model

variable (E : Model) (w : World)

local notation "d" => Model.rho E w
local notation "v" => World.v w
local notation "X" => Theta.x (Model.T E)
local notation "Y" => Theta.y (Model.T E)
local notation "Δ" => discriminant (Model.a E) (Model.b E)

section

variable [Mist.Ultra (World.v w)]

lemma slope_norm {P Q} (hp : P ≠ 0) (hq : Q ≠ 0) (hn : P+Q ≠ 0) (eq : d P = d Q) :
    (d (P+Q))⁻¹ = max (d P)⁻¹ (v (E.T.slope P Q)) := by
  mist only [eq,E.rho_x w hp,E.rho_x w hq,E.rho_x w hn,
    congrArg v (E.chord hp hq hn).sum]

lemma dx_mul {P Q} (hp : P ≠ 0) (hq : Q ≠ 0) (hn : P+Q ≠ 0) (eq : d P = d Q) :
    v (X P - X Q) * d P ^ 3 ≤ d (P+Q) ∧
    v (Y P + Y Q) * d P ^ 4 ≤ d (P+Q) := by

  have c := E.chord hp hq hn
  mist only [E.slope_norm w hp hq hn eq, E.rho_x w hp,E.rho_y w hp,
    E.rho_x w hq,E.rho_y w hq,eq,congrArg v c.slope,congrArg v c.dual]

lemma chordal_upper {P Q} (hp : P ≠ 0) (hq : Q ≠ 0) (h1 : P+Q ≠ 0) (h2 : P-Q ≠ 0) :
    v (X P - X Q) * d P ^ 2 * d Q ^ 2 ≤ d (P+Q) * d (P-Q) := by
  rcases ne_or_eq (d P) (d Q) with ne|eq
  · mist only [ne,E.rho_x w hp,E.rho_x w hq]
  rw [sub_eq_add_neg] at h2
  obtain ⟨dx,dy⟩ := E.dx_mul w hp (neg_ne_zero.mpr hq) h2 (by simpa)
  rw [Theta.x_neg,←sub_eq_add_neg] at dx
  rw [Theta.y_neg,←sub_eq_add_neg,←sub_eq_add_neg] at dy
  mist only [dx,dy,eq,hp,h1,E.slope_norm w hp hq h1 eq,
    congrArg v (E.chord hp hq h1).slope]

/-- The normalized Jacobian, which gives the doubling correction. -/
def correction (P) :=
  max (v (3*X P^2+E.a) * d P ^ 4) (v (2 * Y P) * d P ^ 3)

lemma correction_upper {P} (hp : P ≠ 0) : E.correction w P ≤ 1 := by
  mist only [E.rho_x w hp,E.rho_y w hp] unfold [correction]

lemma correction_exact {P} (hp : P ≠ 0) (small : d P < 1) : E.correction w P = 1 := by
  mist only [E.rho_x w hp,E.rho_y w hp,small,
    congrArg v (by norm_num : (3:ℂ)-2 = 1)] unfold [correction]

lemma correction_lower {P} (hp : P ≠ 0) : v (Δ:ℂ) ≤ E.correction w P := by
  rcases lt_or_eq_of_le (E.rho_le_one w P) with small|big
  · mist only [E.correction_exact w hp small]
  · mist only [big,E.jac w big] unfold [correction]

lemma correction_of_ne {P} (hp : P ≠ 0) (hn : P+P ≠ 0) :
    E.correction w P * d (P+P) = v (2 * Y P) * d P ^ 4 := by
  have dual : E.T.slope P P * (2 * Y P) = 3*X P^2 + E.a := by
    linear_combination (E.chord hp hp hn).dual
  mist +canonProp only [hp,hn,E.slope_norm w hp hp hn rfl,congrArg v dual] unfold [correction]

end

def raw (P : Pt) := Real.log (v (E.T.sigma P.up) / d P)

@[simp] lemma raw_zero : E.raw w 0 = 0 := by simp [raw]

@[simp] lemma raw_neg (P) : E.raw w (-P) = E.raw w P := by
  rw [raw,E.v_sigma_congr w (show pr (-P).up = pr (-P.up) by simp),Theta.sigma_neg]
  simp [raw]

lemma sigma_raw {P : Pt} {z} (hz : pr z = P) :
    v (E.T.sigma z) = d P * Real.exp (E.raw w P) := by
  rw [raw, E.v_sigma_congr w ((pr_up P).trans hz.symm)]
  have nz : E.T.sigma z = 0 ↔ P = 0 := by rw [Theta.sigma_eq_zero,hz]
  mist +canonProp only [nz]

local notation "R" => Model.raw E w

section

variable [Mist.Ultra (World.v w)]

lemma raw_double {P} (hp : P ≠ 0) :
    Real.exp (R (P+P) - 4*R P) = E.correction w P := by
  have s := E.sigma_raw w (pr_up P)
  have hz : pr (P.up+P.up) = P+P := by simp
  rcases ne_or_eq (P+P) 0 with hn|h
  · have q := E.sigma_raw w hz
    rw [Theta.sigma_double,pr_up] at q
    mist +canonProp only [s,q,hn,E.correction_of_ne w hp hn]
  · have q := w.v_eps (hz.trans h)
    rw [E.T.eps_double (by simpa) (by simpa),pr_up,E.fits.A] at q
    rw [h,raw_zero,correction,(E.T.y_eq_zero _).mpr h]
    mist only [s,q]

lemma raw_le_double (P) : R (P+P) ≤ 4*R P := by
  rcases eq_or_ne P 0 with rfl|ne
  · simp
  mist only [E.raw_double w ne,E.correction_upper w ne]

lemma raw_add (P Q) : R (P+Q) + R (P-Q) ≤ 2*(R P + R Q) := by
  rcases eq_or_ne P 0 with rfl|hp
  · simp; linarith

  rcases eq_or_ne Q 0 with rfl|hq
  · simp; linarith
  rcases eq_or_ne (P+Q) 0 with h|h1
  · rw [h, eq_neg_of_add_eq_zero_right h, sub_neg_eq_add, raw_zero, raw_neg]
    linarith [E.raw_le_double w P]
  rcases eq_or_ne (P-Q) 0 with h|h2
  · rw [h, sub_eq_zero.mp h,raw_zero]
    linarith [E.raw_le_double w Q]
  have a := congrArg v (E.T.add_sigma' (u := P.up) («v» := Q.up) (by simpa) (by simpa))
  rw [map_mul, map_mul v _ (_-_),map_mul v (_^_), map_pow, map_pow,
    E.sigma_raw w (pr_up P),E.sigma_raw w (pr_up Q),
    E.sigma_raw w (show pr (P.up+Q.up) = P+Q by simp),
    E.sigma_raw w (show pr (P.up-Q.up) = P-Q by simp),
    pr_up,pr_up,←neg_sub (X P),AbsoluteValue.map_neg] at a
  mist +canonProp only [a,h1,h2,E.chordal_upper w hp hq h1 h2]

omit [Mist.Ultra v] in
lemma exact_or (P) (hex : E.ExactAt w P) : d P < 1 ∨ v (Δ:ℂ) = 1 := by
  cases w with
  | inf => exact hex.elim
  | fin => exact hex.elim (fun h ↦ .inr (Good.unit h _)) Or.inl

lemma finite_metric : ∃ q D, E.MetricAt w (|(Δ:ℝ)|^2) q D := by
  let safe (P) := d P < 1 ∨ v (Δ:ℂ) = 1
  obtain ⟨one,low,-⟩ := w.v_int_both _ E.disc_ne
  have stable (P) : safe P → safe (P+P) := by unfold safe; mist only
  have sharp (P) (hs : safe P) : R (P+P) = 4*R P := by
    rcases eq_or_ne P 0 with rfl|hp
    · simp
    have corr : E.correction w P = 1 := hs.elim (E.correction_exact w hp)
      (fun h ↦ by mist only [h,E.correction_lower w hp,E.correction_upper w hp])
    mist only [E.raw_double w hp,corr]
  have lo (P) : 4*R P - Real.log |(Δ:ℝ)| ≤ R (P+P) := by
    rcases eq_or_ne P 0 with rfl|hp
    · rw [zero_add,raw_zero]; mist only [one]
    mist only [low,one,E.correction_lower w hp,E.raw_double w hp]
  obtain ⟨q,quad,b,ex⟩ := Quadratic.exists_of_upper (E.raw_zero w) (E.raw_add w)
    safe stable sharp _ lo

  refine ⟨q,fun P ↦ d P * Real.exp (R P - q P),by mist only [one],quad,?_,?_,?_,?_,?_⟩
  · intro z
    mist only [E.sigma_raw w (z := z) rfl]
  · intro P
    mist only [one,b P]
  · intro P
    mist only [one,b P]
  · intro P hp
    rw [Set.mem_Icc]
    mist only [one,b P,E.rho_x w hp]
  · intro P hex
    mist only [ex P (E.exact_or w P hex)]

end

end OAI.NumberTheory.RankCircuits.EC.Model
