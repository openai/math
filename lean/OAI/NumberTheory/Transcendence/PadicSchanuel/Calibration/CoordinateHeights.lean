module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.TorusSpecialization

/-!
# Heights of torus coordinates

A coordinatewise schedule bounds logarithmic heights of the unspecialized
torus inputs. The schedule records separately the bounds for the integer
coordinate and the denominator coordinate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
open Filter OAI.NumberTheory.Transcendence.Schanuel.Places

variable {I : Type} {p n L : ℕ} [Fact p.Prime]
variable {C : GrowthScale I} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet C z t tc L} {B : Base P}

def premium (a : ℝ) : ThetaLimit n → ℝ
  | .j => 8 * a
  | .c => 1 - a / 2
  | _ => 0

/-- Raw arithmetic centers, leaving ramp off. -/
def Preset.raw (A : Preset B) (i : I) : ThetaLimit n → ℂ
  | .x j => P.b i j
  | .t => tc
  | .u => 1
  | .j => A.J i
  | .c => (B.D i : ℂ)⁻¹
  | .b | .v | .w => 2

/-- Envelope at a place. `r` pays for forwards coeffs and `b` for penalties.
This lets us say log^+(x) = 0 at a special p-adic place (r=0), while still
budgeting for log^+(1/x). -/
structure Envelope (A : Preset B) (i : I) (N : ℕ) (v : Place) (r b : ℝ) : Prop where
  nonneg : 0 ≤ r
  le : r ≤ b
  a : v.a ≤ r
  logN : |v.log N| ≤ r
  coeff (j h) : v.log ((B.X i j).coeff h) ≤ h * r
  upper (q) : v.log (A.raw i q) ≤ r * C.k i ^ premium C.a q
  lower (q) : -v.log (A.raw i q) ≤ b * C.k i ^ premium C.a q

lemma Base.tc_ne (B : Base P) : tc ≠ 0 := by
  obtain ⟨i, hi⟩ := P.hits.exists
  have h : 0 < (P.μ i).mass (P.bag i 0) :=
    (Real.rpow_pos_of_pos (C.k_pos i) _).trans_le (hi 0)
  have hne : (P.bag i 0).Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty.mp he] at h
    simp [ProductFormula.Law.mass, mean_zero] at h
  obtain ⟨σ, hσ⟩ := hne
  exact fun h0 => B.t_ne (by rw [← hσ.1, h0, map_zero])

lemma Preset.raw_ne (A : Preset B) (i : I) (q : ThetaLimit n) : A.raw i q ≠ 0 := by
  cases q with
  | x j => exact P.b_ne i j
  | t => exact B.tc_ne
  | u => exact one_ne_zero
  | j => exact Nat.cast_ne_zero.mpr (A.J_pos i).ne'
  | c => exact inv_ne_zero (Nat.cast_ne_zero.mpr (B.D_pos i).ne')
  | b | v | w => exact two_ne_zero

variable {A : Preset B}

lemma Envelope.mono {i : I} {N : ℕ} {v : Place} {r b r' b' : ℝ}
    (h : Envelope A i N v r b) (hr : r ≤ r') (hb : b ≤ b') (hle : r' ≤ b') :
    Envelope A i N v r' b' := by
  have hk := C.k_pos i
  exact ⟨h.nonneg.trans hr, hle, h.a.trans hr, h.logN.trans hr,
    fun _ _ => (h.coeff ..).trans (by gcongr),
    fun _ => (h.upper _).trans (by gcongr),
    fun _ => (h.lower _).trans (by gcongr)⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
