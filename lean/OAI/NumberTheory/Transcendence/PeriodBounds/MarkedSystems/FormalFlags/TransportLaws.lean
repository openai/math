module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.FilteredConnections

/-!
# Existence, uniqueness and base naturality of rolling

See also the project's formal holonomy, e.g. OAI.NumberTheory.Transcendence.Exponential.RR.F.Formal.
Here an elementary initial-value problem with a general coefficient
matrix (not necessarily a system of words). Base compatibility
as in OAI.NumberTheory.Transcendence.Schanuel.Holonomy.Differential, here with general zero
curvature rather than commuting forms.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open PowerSeries Matrix

-- Guard for defeq.
set_option maxHeartbeats 30000

namespace IVP

lemma solve_seq {α : Type*} [Nonempty α] (f : ℕ → (ℕ → α) → α)
    (causal : ∀ i x y, (∀ j < i, x j = y j) → f i x = f i y) :
    ∃! x, ∀ i, x i = f i x := by
  obtain ⟨a⟩ := ‹Nonempty α›
  let step i (x : ∀ j, j < i → α) := f i fun j => if h : j < i then x j h else a
  let x := @Nat.strongRec (fun _ => α) step
  have hx i : x i = f i x := by
    conv => lhs; rw [show x = @Nat.strongRec (fun _ => α) step from rfl, Nat.strongRec_eq]
    exact causal _ _ _ fun j h => dite_eq_left h
  refine ⟨x,hx,fun y hy => funext fun i => ?_⟩
  induction i using Nat.strongRecOn with
  | ind i ih => exact (hy i).trans ((causal _ _ _ ih).trans (hx i).symm)

variable {m n R : Type*} [CommRing R]

def row : Matrix m n R⟦X⟧ ≃ (ℕ → Matrix m n R) where
  toFun T k := T.map (coeff k)
  invFun x := of fun i j => PowerSeries.mk fun k => x k i j
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp

lemma zero (T : Matrix m n R⟦X⟧) : row T 0 = T.map constantCoeff := by
  ext; exact congrFun coeff_zero_eq_constantCoeff _

variable [Algebra ℚ R]

lemma succ (T Y : Matrix m n R⟦X⟧) (k : ℕ) :
    row T (k + 1) = (k + 1 : ℚ)⁻¹ • row Y k ↔ row (T.map (derivative (R := R))) k = row Y k := by
  have d : row (T.map (derivative (R := R))) k = (k + 1 : ℚ) • row T (k + 1) := by
    ext
    simp [row, coeff_derivative, Algebra.smul_def, mul_comm]
  rw [d, eq_inv_smul_iff₀ (by positivity)]

public lemma solve [Fintype n] (B : Matrix n n R⟦X⟧) (U : Matrix m n R) :
    ∃! T : Matrix m n R⟦X⟧, T.map constantCoeff = U ∧ T.map (derivative (R := R)) = T * B := by
  let f : ℕ → (ℕ → Matrix m n R) → Matrix m n R
    | 0, _ => U
    | k+1, x => (k + 1 : ℚ)⁻¹ • row (row.symm x * B) k
  refine (row.existsUnique_congr ?_).mpr (solve_seq f ?_)
  · intro T
    rw [← zero, ← row.injective.eq_iff (a := T.map (derivative (R := R)))]
    have s (k) : row T (k + 1) = f (k + 1) (row T) ↔
        row (T.map (derivative (R := R))) k = row (T * B) k := by
      simp only [f, Equiv.symm_apply_apply, succ]
    constructor
    · rintro ⟨h₀,h⟩ (_|k)
      · exact h₀
      · exact (s k).mpr (congrFun h k)
    · exact fun h => ⟨h 0, funext fun k => (s k).mp (h (k+1))⟩
  · rintro (_|k) x y h
    · rfl
    · dsimp only [f]
      congr 1
      ext
      simp only [row,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk,Matrix.map_apply,mul_apply,map_sum,
        coeff_mul,of_apply,coeff_mk]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun p hp => ?_
      simp at hp
      rw [h p.1 (by omega)]

public lemma unique [Fintype n] {B : Matrix n n R⟦X⟧} {T U : Matrix m n R⟦X⟧}
    (dT : T.map (derivative (R := R)) = T * B) (dU : U.map (derivative (R := R)) = U * B)
    (init : T.map constantCoeff = U.map constantCoeff) : T = U :=
  (solve B _).unique ⟨init,dT⟩ ⟨rfl,dU⟩

end IVP

variable {m n : Type} {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

namespace Panel

variable {p : ℕ} [Fact p.Prime] {H : Hall} [DecidableEq n] [Fintype n]
    {X : Panel p H n}

public lemma roll (X : Panel p H n) (r : H.A →+* R⟦X⟧) :
    ∃! T, X.Roll r T :=
  (existsUnique_congr fun _ => ⟨fun ⟨a,b⟩ => And.intro a b, fun ⟨a,b⟩ => ⟨a,b⟩⟩).mpr
    (IVP.solve _ _)

namespace Roll

variable {r : H.A →+* R⟦X⟧} {T : Matrix n n R⟦X⟧}

public lemma unit (h : X.Roll r T) : IsUnit T := by
  rw [isUnit_iff_isUnit_det, PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
  change IsUnit (T.map constantCoeff).det
  rw [h.init, det_one]
  exact isUnit_one

open KaehlerDifferential in
public lemma matrix_comm (X : Panel p H n)
    (x : H.A →+* R) (f : R →+* S) (d : Derivation ℚ R R) (e : Derivation ℚ S S)
    (h : ∀ a, f (d a) = e (f a)) :
    (X.matrix x d).map f = X.matrix (f.comp x) e := by
  have : RingHomCompTriple x f (f.comp x) := ⟨rfl⟩
  have : (f.toSemilinearMap.comp (impulse x d) : Ω[H.A⁄ℚ] →ₛₗ[f.comp x] S) =
      impulse (f.comp x) e :=
    LinearMap.ext_on_range (span_range_derivation ℚ H.A) fun a => by
      rw [impulse_D]
      change f (impulse x d _) = _
      rw [impulse_D, h]
      rfl
  exact Matrix.ext fun i j => DFunLike.congr_fun this (X.conn i j)

open KaehlerDifferential in
lemma matrix_zero (X : Panel p H n) (x : H.A →+* R) : X.matrix x 0 = 0 := by
  have : impulse x 0 = 0 :=
    LinearMap.ext_on_range (span_range_derivation ℚ H.A) fun a => by rw [impulse_D]; rfl
  rw [matrix, this]
  rfl

public lemma push (h : X.Roll r T) (f : R →+* S) :
    X.Roll ((PowerSeries.map f).comp r) (T.map (PowerSeries.map f)) where
  init := by
    have : (T.map constantCoeff).map f = 1 := by rw [h.init]; simp
    exact this
  ode := by
    have g a : PowerSeries.map f (derivative (R := R) a) = derivative (R := S) (PowerSeries.map f a) := by
      ext
      simp [coeff_derivative]
    rw [← matrix_comm _ _ _ ((derivative (R := R)).restrictScalars ℚ) _ g,
      ← Matrix.map_mul, ← h.ode]
    exact Matrix.ext fun _ _ => (g _).symm

-- As in OAI.NumberTheory.Transcendence.IteratedPeriods.J.Connection, derivative of a matrix product
-- (short port from OAI.NumberTheory.Transcendence.Schanuel.Holonomy.Differential to keep imports small).
public lemma dprod {R S m n k : Type} [CommRing R] [CommRing S] [Algebra S R] [Fintype n]
    (d : Derivation S R R) (A : Matrix m n R) (B : Matrix n k R) :
    (A * B).map d = A.map d * B + A * B.map d := by
  ext
  simp [mul_apply, d.leibniz, Finset.sum_add_distrib, add_comm, mul_comm]

omit [Algebra ℚ R] [DecidableEq n] [Fintype n] in
lemma fresh (V : Matrix m n R) :
    (V.map C).map (derivative (R := R)) = 0 := Matrix.ext fun _ _ => derivative_C

public lemma pre (h : X.Roll r T) (V : Matrix m n R) :
    (V.map C * T).map (derivative (R := R)) =
      V.map C * T * X.matrix r ((derivative (R := R)).restrictScalars ℚ) := by
  rw [dprod, fresh, h.ode, Matrix.zero_mul, zero_add, Matrix.mul_assoc]

public lemma base (h : X.Roll r T) (hX : X.Lit)
    (d : Derivation ℚ R R) (e : Derivation ℚ R⟦X⟧ R⟦X⟧)
    (g : ∀ a, constantCoeff (e a) = d (constantCoeff a))
    (c : Function.Commute (derivative (R := R)) e) :
    T.map e + (X.matrix (constantCoeff.comp r) d).map C * T =
      T * X.matrix r e := by
  set D := (derivative (R := R)).restrictScalars ℚ
  set B := X.matrix r D
  set J := X.matrix r e
  have k : ⁅e,D⁆ = 0 := by
    ext a : 1
    exact sub_eq_zero.mpr (c a).symm
  have mc := hX.flat r e D
  rw [k,matrix_zero] at mc
  have dB : B.map e = J.map (derivative (R := R)) + (B * J - J * B) := by
    rw [← sub_eq_iff_eq_add', eq_sub_iff_add_eq]
    exact sub_eq_zero.mp mc.symm
  rw [← matrix_comm _ _ _ _ _ g, ← eq_sub_iff_add_eq']
  change (J.map constantCoeff).map C * T = _
  refine IVP.unique (B := B) (h.pre _) ?_ ?_
  · have eT : (T.map e).map (derivative (R := R)) = (T.map (derivative (R := R))).map e :=
      Matrix.ext fun _ _ => c _
    have dT : T.map (derivative (R := R)) = T * B := h.ode
    rw [Matrix.map_sub _ (_root_.map_sub _), dprod, eT, dT, dprod, dB, Matrix.mul_add,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    abel
  · have init : (T.map e).map constantCoeff = 0 := by
      have : (T.map e).map constantCoeff = (T.map constantCoeff).map d :=
        Matrix.ext fun _ _ => g _
      rw [this,h.init]
      ext
      simp [Matrix.one_apply, apply_ite d]
    rw [Matrix.map_sub _ (_root_.map_sub _),init, sub_zero, Matrix.map_mul, Matrix.map_mul,
      h.init, Matrix.one_mul, Matrix.mul_one]
    exact Matrix.ext fun _ _ => constantCoeff_C _

end Roll
end Panel
end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
