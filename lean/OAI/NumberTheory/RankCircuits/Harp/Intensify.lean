/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Ceiling

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp

open NSA Growth ScaleSeq EC Igneous

/-- Multiply to a price strictly above the floor (still tiny). -/
@[internal] def gain (q : ℝˢ) : ℕˢ := hnceil (hsqrt (hsqrt (q + gravel) / q))

@[internal, trop_unfold] def gained (q : ℝˢ) : ℝˢ :=
  q * (gain q : ℝˢ)^2

variable {E : Env} {I : Obj.{0}} {g : Scale} {q : ℝˢ}

theorem Fine.gains (h : Fine E g q) :
    0 < (gain q : ℝˢ) ∧ gravel ≺ₐ[g.v] gained q ∧ Fine E g (gained q) ∧ Literal E (gained q) := by
  have ce (x : ℝˢ) (hx : 0 ≤ x) : x ≤ (hnceil x : ℝˢ) ∧ (hnceil x : ℝˢ) ≤ x + 1 := by
    standardize with hx; exact ⟨Nat.le_ceil x,(Nat.ceil_lt_add_one hx).le⟩
  unfold gained gain
  trop [ce (hsqrt (hsqrt (q + gravel) / q)) (by trop)]

@[internal] def timesRow (m : ℕˢ) (v : Slant I) : Slant I :=
  ★(fun b i => (m : ℤ) * v b i)

theorem timesRow_cast (m) (v : Slant I) (b i) :
    (timesRow m v b i : ℝˢ) = (m : ℝˢ) * v b i := by standardize; simp

theorem Pool.rod_timesRow (P : Pool E I) [f : HFinite I] (m v) :
    P.rod (timesRow m v) = m • P.rod v := by
  standardize with f
  let := Fintype.ofFinite I
  funext x
  simp only [Pi.smul_apply,Spectral.Pool.rod,finsum_eq_sum_of_fintype,mul_smul,natCast_zsmul,
    Finset.smul_sum]

namespace Query

variable (u : Query E I)

@[internal] def doubleStop (m : ℕˢ) (q : ℝˢ) : Query E I :=
  .mk (timesRow m u.vec) u.test q

@[simp] theorem doubleStop_vec (m q) : (u.doubleStop m q).vec = timesRow m u.vec := by standardize; rfl
@[simp] theorem doubleStop_test (m q) : (u.doubleStop m q).test = u.test := by standardize; rfl
@[simp] theorem doubleStop_rate (m q) : (u.doubleStop m q).rate = q := by standardize; rfl

@[internal] def intensify : Query E I :=
  u.doubleStop (gain u.rate) (gained u.rate)

@[internal] def component (r : Rung E) : Query E I :=
  u.doubleStop (ratio E u.rate r) (octaveTotal E u.rate 0)

end Query

namespace Pool

variable (P : Pool E I) {u : Query E I}

theorem shape_doubleStop (hu : 0 < u.rate) (m q b i) :
    P.shape (u.doubleStop m q) b i = ((m : ℝˢ) * hsqrt u.rate / hsqrt q) * P.shape u b i := by
  have ne : hsqrt u.rate ≠ 0 := by trop
  simp only [shape,Query.doubleStop_vec,Query.doubleStop_rate,factor,timesRow_cast]
  field_simp

theorem shape_component (hu : 0 < u.rate) (r b i) :
    P.shape (u.component r) b i = rho E u.rate r * P.shape u b i :=
  P.shape_doubleStop hu _ _ _ _

theorem shape_intensify (hu : Fine E g u.rate) (b i) :
    P.shape u.intensify b i = P.shape u b i := by
  have e (a c : ℝˢ) (ha : 0 < a) (hc : 0 < c) :
      c * hsqrt a / hsqrt (a * c^2) = 1 := by
    standardize with ha hc
    rw [Real.sqrt_mul ha.le,Real.sqrt_sq hc.le,mul_comm]
    exact div_self (by positivity)
  rw [Query.intensify,shape_doubleStop _ hu.1,gained,e _ _ hu.1 hu.gains.1,one_mul]

variable {P}

theorem Valid.component (h : P.Valid g u) (r) : P.Clear g (u.component r) := by
  refine ⟨⟨?_,?_,fun b i => ?_⟩, ?_⟩
  · simpa [Query.component] using h.fine.total
  · simpa [Query.component] using h.priced
  · rw [shape_component _ h.fine.1]
    exact (h.fine.rho_mod r).mul (h.mod _ _)
  · simpa [Query.component] using h.fine.literal_total

theorem Valid.intensify (h : P.Valid g u) : P.Clear g u.intensify := by
  refine ⟨⟨?_,?_,fun b i => ?_⟩, ?_⟩
  · simpa [Query.intensify] using h.fine.gains.2.2.1
  · simpa [Query.intensify] using h.priced
  · rw [shape_intensify _ h.fine]; exact h.mod _ _
  · simpa [Query.intensify] using h.fine.gains.2.2.2

end Pool

end OAI.NumberTheory.RankCircuits.Harp
