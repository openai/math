module

public import OAI.NumberTheory.Transcendence.Compiler.Thin
public import OAI.NumberTheory.Transcendence.Arith.Often
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Defs
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Lift
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Torsion-label protocols

The good, thin and nearby notions that occur in our interface to §§E, D,
and F of paper 1. A label has an image in Q/Z per top coordinate. Complex
tubes are encoded by matrices (taking fresh de Rham parameters to top
de Rham coordinates), and the corresponding sample points in the
sensor are lifts plus vectors from these tubes, in Betti coordinates.

Here lifts need not be canonical. They are bounded rational lifts if
unrounded (`q = 0`); otherwise they are coarse (`O(1/q)`) roundings
onto a grid. We only need shifts of labels at the protocol steps that
do not disturb corresponding samples: small arbitrary shifts in the
rounded case, and shifts absorbed by the tube otherwise. At good and
thin tests the lifts themselves matter; at intermediate steps there
are no lifts in the data.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L
open Compiler Arith Matrix

variable {T I : Type} [Fintype T] [DecidableEq T]

def samplePt (P : GL T ℂ) (d : T → ℚ) (z : T → ℂ) :=
  (fun j => (d j : ℂ)) + P⁻¹.val *ᵥ z

/-- Good interpolation. We use the full top space and count occurrences
(repetitions of labels are allowed). -/
def Good [Fintype I] (P : GL T ℂ) (a : ℝ) (q k : ℕ) (labels : I → T → QZ)
    (Λ : Matrix T T ℂ) (h : ℝ) : Prop :=
  ∃ (d : I → T → ℚ) (x : I → T → ℂ),
    (∀ i j, IsLift a q (labels i j) (d i j)) ∧
    (∀ i, ‖x i‖ ≤ Real.exp h) ∧
    Samples.Resolves (k - 1) h (fun i => samplePt P (d i) (Λ *ᵥ x i))

/-- Terminal: for any one simultaneous choice of samples in the tubes one
has a cheap cover. -/
def Terminal {J : Type} [Fintype J] (P : GL T ℂ) (a : ℝ) (q k : ℕ) (labels : I → T → QZ)
    (Λ : Matrix T J ℂ) : Prop :=
  ∃ d : I → T → ℚ,
    (∀ i j, IsLift a q (labels i j) (d i j)) ∧
    ∀ x : I → J → ℂ, Samples.Thin a k (fun i => samplePt P (d i) (Λ *ᵥ x i))

/-- Allowed shift of labels. We use matrices which are identity on the
shifts. -/
def Nearby (P : GL T ℂ) (q : ℕ) (δ : ℝ) (Λ : Matrix T T ℂ)
    (u u' : T → QZ) : Prop :=
  ∃ v : T → ℚ, QZ.mk ∘ v = u' - u ∧ ‖v‖ ≤ δ ∧
    (q = 0 → let z := P.val *ᵥ fun j => (v j : ℂ); Λ *ᵥ z = z)

namespace Arch

variable (P : GL T ℂ) (ρ : GQ →* GL T ZHat)

/-- Radius for a protocol with `t` bridges, each receiving proportion
at least `1/r`. The exponent `e` is absolute, and `C` is a uniform
complexity bound. -/
def radius (e : ℕ) (C : ℝ) (q t : ℕ) (r : ℝ) :=
  Real.exp (-(C * (((t : ℝ)+1) * r) ^ e)) / ((q : ℝ)+1)

/-- Protocol descent, indexed by remaining number of bridges. `a` is
a slack constant governing several charges, including the terminal
density. At each move there must be a sufficient proportion of
Galois conjugations fixing the matrix parameter `Λ` admitting the
desired next step. The new labels must be killed by the same `n`.
Terminal and shift conditions refer to the perturbed `Λ'`. -/
def March (a : ℝ) (q k n : ℕ) (δ r : ℝ) (Λ : Matrix T T qbar) (Λ' : Matrix T T ℂ) :
    ℕ → (I → T → QZ) → Prop
  | 0, u => Often (1/a) fun g =>
      Λ.map g = Λ ∧ Terminal P a q k (fun i => mv (ρ g).val (u i)) Λ'
  | j+1, u => Often (1/r) fun g =>
      Λ.map g = Λ ∧ ∃ u' : I → T → QZ, n • u' = 0 ∧
        (∀ i, Nearby P q δ Λ' (mv (ρ g).val (u i)) (u' i)) ∧
        March a q k n δ r Λ Λ' j u'

/-- This protocol bound uses `e` as absolute exponent, `a` to charge
lifts, Thin saving and terminal proportion, and `C` as overall cost.
Quantities fixed before alphabet choice and jet growth occur far
outside. There is no effectiveness requirement on the final lower
bound `N` (also controlling tube perturbation tolerance and height
bound). -/
def Bound (e : ℕ) (a C : ℝ) : Prop :=
  ∀ (k : ℕ), C ≤ k →
  ∀ (q n t : ℕ) (r : ℝ), 0 < n → 1 ≤ r →
  ∃ N : ℕ, 0 < N ∧
    ∀ (m : ℕ), N ≤ m →
    ∀ (I : Type) [Fintype I], Fintype.card I ≤ k ^ Fintype.card T →
    ∀ (u : I → T → QZ) (Λ : Matrix T T qbar) (Λ' : Matrix T T ℂ),
      n • u = 0 →
      affineHeight (fun ij : T × T => Λ ij.1 ij.2) ≤ (m : ℝ) / N →
      (∀ i j, ‖(Λ i j : ℂ)‖ ≤ Real.exp ((m : ℝ)/N)) →
      (∀ i j, ‖(Λ i j : ℂ) - Λ' i j‖ ≤ Real.exp (-((N : ℝ) * m))) →
      Good P a q k u (Λ.map qbar.val) ((m : ℝ)/N) →
      ¬March P ρ a q k n (radius e C q t r) r Λ Λ' t u

end Arch

variable {P : GL T ℂ} {ρ : GQ →* GL T ZHat}
variable [Fintype I] {a C h : ℝ} {q k : ℕ} {u : I → T → QZ}

lemma Good.mono {Λ : Matrix T T ℂ} (hg : Good P a q k u Λ h) {h' : ℝ} (hh : h ≤ h') :
    Good P a q k u Λ h' := by
  obtain ⟨d, x, hd, hx, res⟩ := hg
  refine ⟨d, x, hd, fun i => (hx i).trans (Real.exp_le_exp.mpr hh), ?_⟩
  intro t ht z hz
  obtain ⟨v, hv, r⟩ := res t ht z hz
  exact ⟨v, hv.trans (Real.exp_le_exp.mpr (by gcongr)), r⟩

namespace Arch
open Filter

lemma Bound.no_march_zero {e n t : ℕ} {r : ℝ} (H : Bound P ρ e a C) (hk : C ≤ k) (hn : 0 < n)
    (hr : 1 ≤ r) (hI : Fintype.card I ≤ k ^ Fintype.card T) (hu : n • u = 0)
    (hg : Good P a q k u 0 h) :
    ¬March P ρ a q k n (radius e C q t r) r 0 0 t u := by
  obtain ⟨N, hN, H⟩ := H k hk q n t r hn hr
  have ht : Tendsto (fun m : ℕ => (m : ℝ) / N) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)
  obtain ⟨m, hm, hm'⟩ := ((eventually_ge_atTop N).and (ht.eventually
    (eventually_ge_atTop (max h (affineHeight fun _ : T × T => (0:qbar)))))).exists
  obtain ⟨hh, hz⟩ := max_le_iff.mp hm'
  refine H m hm I hI u 0 0 hu hz (fun _ _ => ?_) (fun _ _ => ?_) ?_
  · simpa using Real.exp_nonneg ((m:ℝ) / N)
  · simpa using Real.exp_nonneg (-((N:ℝ)*m))
  · rw [Matrix.map_zero _ (map_zero _)]
    exact hg.mono hh

end Arch
end OAI.NumberTheory.Transcendence.MumfordTate.L
