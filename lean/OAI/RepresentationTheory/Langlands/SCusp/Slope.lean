module

public import OAI.RepresentationTheory.Langlands.SCusp.LiftShift

/-!
# Positive-depth Cartan support
-/

@[expose] public section

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp

open NumberTheory.Langlands

open IsLocalRing

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {n : Type} [Fintype n] [DecidableEq n]

open ResidueMatrix

/-- A two-factor Cartan witness of slopes a:
the first factor is a unitary lattice basis change, the second
reflects the slopes. Specifically g = d*k, d may include an
additional (left) unitary. -/
def Slopes (g : GP n K) (a : n → ℤ) : Prop :=
  ∃ (d k : GP n K) (u v : GP n (resField K)), g = d*k ∧
    Film 0 0 0 k.val u.val ∧ Film 0 (fun i => (a i : ℝ)) 0 d.val v.val

variable {Y : M n (resField K)} {π : SmRep (GP n K)}
  {p : Pulse (resField K)} {m : ℤ} {x y : π}

lemma dual_fixed {t : ℝ} {w : n → ℝ} {d : GP n K} {v : GP n (resField K)}
    (b : Mirror π) (hx : StrictFixed 0 t x) (hd : Film 0 w 0 d.val v.val)
    {g : GP n K} (hg : Leap w t g 0) (y : π) :
    b.pair x (π.ρ d (π.ρ g y)) = b.pair x (π.ρ d y) := by
  have k := hg.conj hd
  rw [mul_zero,zero_mul] at k
  have hh : π.ρ (d*g*d⁻¹)⁻¹ x = x := by
    simpa only [← π.ρ_mul,inv_mul_cancel,π.ρ_one] using
      congrArg (π.ρ (d*g*d⁻¹)⁻¹) (hx k).symm
  rw [← π.ρ_mul, show d*g = d*g*d⁻¹*d by rw [inv_mul_cancel_right],
    π.ρ_mul, b.move, hh]

lemma barrier (ht : 0 < (m : ℝ)) (b : Mirror π)
    (hx : StrictFixed 0 m x) (hy : Ringing p 0 m Y y)
    (a : n → ℤ) {d : GP n K} {v : GP n (resField K)}
    (hd : Film 0 (fun i => (a i : ℝ)) 0 d.val v.val)
    (hn : b.pair x (π.ρ d y) ≠ 0) :
    Y.BlockTriangular (fun i => -a i) := by
  intro i j hij
  have h : (a i : ℝ) < (a j : ℝ) := by exact_mod_cast (neg_lt_neg_iff.mp hij)
  apply p.detect
  intro u
  obtain ⟨c,hc⟩ := Foil.lift m u
  let A := Matrix.single j i c
  have hA : Film 0 0 (m : ℝ) A (Matrix.single j i u) :=
    Film.single (by simpa [cost] using hc)
  have k : Film (fun i => (a i : ℝ)) (fun i => (a i : ℝ)) (m : ℝ) A 0 := by
    simpa using (Film.single (i:=j) (j:=i) (w:=fun i => (a i : ℝ))
      (z:=fun i => (a i : ℝ)) (t:=m) (hc.drop (by unfold cost; linarith)))
  obtain ⟨g,hg⟩ := Leap.realize ht hA
  rw [← hg] at hA k
  have e := dual_fixed b hx hd k y
  rw [hy hA,map_smul,map_smul,flick_single,smul_eq_mul] at e
  exact mul_right_cancel₀ hn (by rw [zero_mul,p.zero,one_mul]; exact e)

lemma slope_dvd [Nonempty n] (ht : 0 < (m : ℝ)) (b : Mirror π)
    (hj : Joint (slot 0) Y)
    (hs : ∀ z : resField K, (Y + z • (1 : M n (resField K))).det ≠ 0)
    (hx : Ringing p 0 m Y x) :
    ∃ d : ℕ, 1 < d ∧ ∀ (g : GP n K) a,
      Slopes g a → b.pair x (π.ρ g x) ≠ 0 → (d : ℤ) ∣ ∑ i, a i := by
  rw [show slot (0 : n → ℝ) = 0 by funext i; simp [slot]] at hj
  obtain ⟨d,hd,k⟩ := primary_divisibility Y hj.unshifted hs
  refine ⟨d,hd,?_⟩
  rintro _ a ⟨d',k',u,v,rfl,hk,hd'⟩ hn
  rw [π.ρ_mul] at hn
  have hv := hx.frame hk.inv
  rw [inFrame,inv_inv,inv_inv, ← mul_assoc] at hv
  simpa only [Finset.sum_neg_distrib,dvd_neg] using k u _ (barrier ht b hx.strict hv a hd' hn)

end OAI.RepresentationTheory.Langlands.SCusp
