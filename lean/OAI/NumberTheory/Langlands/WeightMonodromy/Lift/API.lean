module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Model
public import OAI.NumberTheory.Langlands.TiltOfCp

/-!
# Arithmetic interpolation interface

Local form needed from Paper 8, Prop. eg:interpolation: readings of
inertia elements mod `p^r` admit interpolation after one common
multiplier. The constant `γ` here is 1/2.

We phrase the lifting conclusion in tilt coordinates: take any
tilt lift, then apply Frobenius to return to the original scale.
This avoids mentioning the ring `W(O_C/p)` (the quotient maps from
`O_C` and `O_{C^♭}` identify the two reductions). The accuracy
test uses Teichmüller digits of a Witt difference (equivalently one
can use its Witt coordinates, the `p^i` powers of the digits). All
polynomials here are allowed to have `C` coefficients.

In fact, we require one polynomial per coordinate globally on the
depth-`c` domain, not a separate choice at each depth.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open ArithmeticGeometry.Langlands Langlands

open Filter Polynomial

variable {p : ℕ} [Fact p.Prime]

/-- The standard `[ε]-1`. -/
def mu (p : ℕ) [Fact p.Prime] : AinfC p :=
  WittVector.teichmuller p (Tilt.eps p) - 1

variable {ι κ : Type}

/-- The finite model marks all the readings mod `p^r`. -/
def Marked (A : inertia p → ι → ℤ_[p]) (m : Model p) (r : ℕ) : Prop :=
  ∀ g g' : inertia p, (g : Gp p) • m.pi = (g' : Gp p) • m.pi →
    ∀ i, PadicInt.toZModPow r (A g i) = PadicInt.toZModPow r (A g' i)

/-- Interpolation after pulling back along an integral polynomial `f`.
`r` = word length, `w` = upper weight bound, `c` = depth for integrality,
`k` = threshold depth for agreement with inertia readings, `H` =
target depth, `N` = Frobenius scale. -/
structure Chart (A : inertia p → ι → ℤ_[p]) (m : Model p) (r w c k H N : ℕ) where
  f : (Cp p)[X]
  coeff (j : ℕ) : ‖f.coeff j‖ ≤ 1
  disk (Y) : ‖Y‖ < 1 → ‖f.eval Y‖ < 1
  surj (x) : ‖x‖ < 1 → ∃ Y, ‖Y‖ < 1 ∧ f.eval Y = x
  model : Model p
  prod (Y) (hY : ‖Y‖ < 1) :
    prodDist m.roots (f.eval Y) = prodDist model.roots Y
  P : ι → Fin r → (Cp p)[X]
  integral (Y) (hY : ‖Y‖ < 1) (hd : prodDist m.roots (f.eval Y) ≤ radius p c)
    (i j) : ‖(P i j).eval Y‖ ≤ 1
  near (h : ℕ) (hk : k ≤ h) (hH : h ≤ H) (Y) (hY : ‖Y‖ < 1)
    (hd : prodDist m.roots (f.eval Y) ≤ radius p h)
    (g : inertia p) (hg : Nearest m.roots (f.eval Y) ((g : Gp p) • m.pi))
    (i) (x : AinfC p)
    (hx : ∀ j : Fin r, dist (x.coeff j).val.sharp ((P i j).eval Y) ≤ (p : ℝ)⁻¹)
    (j : ℕ) (hj : j < r) :
    Deep p (((Witt.frob ^ N) x - mu p ^ w * algebraMap _ _ (A g i)).digit j)
      ((h : ℝ) / 2)

/-- Arithmetic interpolation property. -/
def CanLift (A : inertia p → ι → ℤ_[p]) (w c : ℕ) : Prop :=
  ∀ (r : ℕ) (m : Model p), Marked A m r →
    ∃ k ≥ c, ∀ H : ℕ, ∀ᶠ N : ℕ in atTop, Nonempty (Chart A m r w c k H N)

/-- Matrix form allowing arbitrary linear readings. -/
def MatrixCanLift (ρ : inertia p → Matrix κ κ ℤ_[p]) (w c : ℕ) : Prop :=
  ∀ (ι : Type) [Finite ι] (L : ι → Matrix κ κ ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p]),
    CanLift (fun g i => L i (ρ g)) w c

end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
