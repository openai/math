module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.GrowthScale.PowerBounds
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.TorusMarking
public import OAI.NumberTheory.Transcendence.Schanuel.Places.Height
import OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Series

/-!
# Coordinate heights at the selected finite places

The arc interpolation has integral coefficients at the selected finite
places. As a result the forward logarithmic height bounds are zero.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Places.Place
open Real

/-- Summing with geometric decay; special treatment for finite v. -/
public lemma range_geom (v : Place) (δ : ℝ) (hδ : v.a * Real.log 2 ≤ δ)
    (n : ℕ) {r : ℝ} {f : ℕ → ℂ} (h : ∀ i, i < n → v.abv (f i) ≤ exp (r - i * δ)) :
    v.abv (∑ i ∈ Finset.range n, f i) ≤ exp (v.a * Real.log 2 + r) := by
  induction n generalizing r f with
  | zero => simpa using exp_nonneg (v.a * Real.log 2 + r)
  | succ n ih =>
    rw [Finset.sum_range_succ']
    apply v.add_le _ (by simpa using h 0 (by omega))
    apply (ih (r := r-δ) _).trans (exp_le_exp.mpr (by linarith))
    intro i hi
    rw [show r - δ - i * δ = r - ↑(i+1 : ℕ) * δ by push_cast; ring]
    exact h (i+1) (by omega)

public lemma rise_geom (v : Place) (Q : Polynomial ℂ) (hQ : Q.coeff 0 = 1)
    (σ : ℂ →+* ℂ) (y : ℂ) {b c : ℝ}
    (hf : ∀ i, v.abv (σ (Q.coeff i)) ≤ exp (i * b))
    (hy : v.abv y ≤ exp c) (hc : b + c ≤ -(v.a * Real.log 2)) :
    v.abv (Q.eval₂ σ y - 1) ≤ exp (v.a * Real.log 2 + (b + c)) := by
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ', pow_zero, hQ,
      map_one, one_mul, add_sub_cancel_right]
  apply v.range_geom (-(b+c)) (by linarith)
  intro i _
  rw [show b+c-i*(-(b+c)) = ↑(i+1 : ℕ)*b + ↑(i+1 : ℕ)*c by push_cast; ring]
  apply v.mul_le (hf _)
  rw [map_pow, exp_nat_mul]
  exact pow_le_pow_left₀ (v.abv.nonneg _) hy _

end OAI.NumberTheory.Transcendence.Schanuel.Places.Place

namespace OAI.NumberTheory.Transcendence.PadicSchanuel
open Filter OAI.NumberTheory.Transcendence.Schanuel.Places

namespace ProductFormula

variable {p : ℕ} [Fact p.Prime]

public lemma padicPlace_coprime (σ : PadicAlgEquiv p) {n : ℕ} (h : Nat.Coprime p n) :
    (padicPlace σ).abv n = 1 := by
  change ‖σ (n : ℂ)‖ = 1
  rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
  exact Padic.norm_natCast_eq_one_iff.mpr h

private lemma charge_natural (σ : PadicAlgEquiv p) {n : ℕ} (hn : 0 < n) :
    (padicPlace σ).log n ≤ 0 ∧ -(padicPlace σ).log n ≤ Real.log n := by
  constructor
  · apply Real.log_nonpos ((padicPlace σ).abv.nonneg _)
    exact (finitePlaceOfPadicEquiv σ).nonarch.apply_natCast_le_one
      (by simp) (map_one _)
  change -Real.log ‖σ n‖ ≤ _
  rw [map_natCast, ← Real.log_inv]
  exact Real.log_le_log (inv_pos.mpr (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hn.ne')))
    (PadicComplex.LogTheory.inv_norm_natCast_le p _ _)

end ProductFormula

namespace Calibration

variable {I : Type} {p n L : ℕ} [Fact p.Prime]
variable {C : GrowthScale I} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet C z t tc L} {B : Base P}

public lemma Base.tlog_neg (B : Base P) : Real.log ‖t‖ < 0 :=
  Real.log_neg (norm_pos_iff.mpr B.t_ne) B.t_lt

public lemma Preset.envelope_loc (A : Preset B) :
    ∀ᶠ i in C.U, ∀ digit σ, σ ∈ P.bag i digit → ∀ N : ℕ, Nat.Coprime p N →
      Envelope A i N (ProductFormula.padicPlace σ) 0 (cap (C.k i) C.a) := by
  have apos : 0 < C.a / 10000 := by linarith [C.a_pos]
  filter_upwards [B.paid, (C.sub_const (-Real.log ‖t‖)).le apos,
      (C.sub_const (Real.log 2)).le apos, A.J_log.le
        (show _ < C.a / 10000 + 8 * C.a by linarith)]
    with i pay tcap twoCap jcap digit σ hσ N cop
  let v := ProductFormula.padicPlace σ
  have av : v.a = 0 := rfl
  have cap0 : 0 ≤ cap (C.k i) C.a := (C.kpow_pos i _).le
  have vt : v.abv tc = ‖t‖ := congrArg _ hσ.1
  have vt' : v.abv tc ≤ Real.exp (Real.log ‖t‖) := vt.le.trans (Real.le_exp_log _)
  have cp (j h) : v.abv ((B.X i j).coeff h) ≤ 1 := pay digit σ hσ j h
  have b (j) : v.log (P.b i j) = 0 := by
    have close : v.abv (P.b i j - 1) < 1 := by
      rw [← B.eval_tc]
      change v.abv ((B.X i j).eval₂ (RingHom.id _) tc - 1) < 1
      exact (v.rise_geom _ (B.coeff_zero ..) _ tc (b := 0)
        (fun h => by simpa using cp j h) vt' (by simpa [av] using B.tlog_neg.le)).trans_lt
          (Real.exp_lt_one_iff.mpr (by simpa [av] using B.tlog_neg))
    have na : IsNonarchimedean v.abv := (ProductFormula.finitePlaceOfPadicEquiv σ).nonarch
    have unit : v.abv (P.b i j) = 1 := by
      simpa using na.add_eq_right_of_lt v.abv.map_neg (close.trans_le (map_one v.abv).ge)
    simp [Place.log, unit]
  have cost (q) : v.log (A.raw i q) ≤ 0 ∧
      -v.log (A.raw i q) ≤ cap (C.k i) C.a * C.k i ^ premium C.a q := by
    cases q with
    | x j => simpa [raw, b, premium] using cap0
    | u => simpa [raw, premium] using cap0
    | t => simpa [raw, premium, Place.log, vt, cap] using And.intro B.tlog_neg.le tcap
    | j =>
      obtain ⟨a, c⟩ := ProductFormula.charge_natural σ (A.J_pos i)
      exact ⟨a, c.trans (by rwa [cap, premium, ← Real.rpow_add (C.k_pos i)])⟩
    | c =>
      have hv : v.log (B.D i) = 0 := by
        simp [Place.log, v, ProductFormula.padicPlace_coprime σ (B.D_coprime i)]
      simpa [raw, hv] using mul_nonneg cap0 (C.kpow_pos i (premium (n := n) C.a .c)).le
    | b | v | w =>
      have two : v.log 2 ≤ 0 ∧ -v.log 2 ≤ Real.log 2 := by
        simpa [v] using ProductFormula.charge_natural σ Nat.zero_lt_two
      simpa [raw, premium, cap] using And.intro two.1 (two.2.trans twoCap)
  refine ⟨le_rfl, cap0, av.le, ?_, ?_, fun q => ?_, fun q => (cost q).2⟩
  · simp [Place.log, ProductFormula.padicPlace_coprime σ cop]
  · intro j h
    rw [mul_zero]
    exact Real.log_nonpos (v.abv.nonneg _) (cp j h)
  · rw [zero_mul]
    exact (cost q).1

end Calibration
end OAI.NumberTheory.Transcendence.PadicSchanuel
