module

public import OAI.NumberTheory.ShaFiniteness.Pad.Defs
public import OAI.NumberTheory.ShaFiniteness.Green.Base
public import OAI.NumberTheory.RankCircuits.EC.Disk
import OAI.NumberTheory.ShaFiniteness.Pad.Transport
import OAI.NumberTheory.ShaFiniteness.Green.Defined

/-!
# A point of prescribed depth
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits Real Module
open EC
namespace OAI.NumberTheory.ShaFiniteness

private lemma impossible_y (w : World) [Mist.Ultra w.v] (a b : ℤ) (t y : ℂ)
    (ht : 2 ≤ w.v t) (hy : y^2 = (t^2)^3 + a*t^2 + b)
    (h : w.v (t^3 + -y) = w.v (t^3 + y)) : False := by
  have h₁ : (t^3 + y) + (t^3 + -y) = 2*t^3 := by ring
  have h₂ : (t^3 + y)*(t^3 + -y) = -(a*t^2 + b) := by linear_combination -hy
  have htwo : (2:ℝ)⁻¹ ≤ w.v 2 := by simpa using (w.v_nat_both 2 (by decide)).2.1
  mist only [congrArg w.v h₁, congrArg w.v h₂, ht, htwo, h]

/-- At any positive integer depth there is a ℚp-point there. -/
lemma exists_depth (E : Geo) {p : Nat.Primes} (e : Pad p) (n : ℕ) (hn : 0 < n) :
    ∃ P ∈ Defined E (padQ e), E.rho (.fin e) P = ((p.val : ℝ)⁻¹)^n := by
  let t := (p.val : ℂ)⁻¹ ^ n
  let w := World.fin e
  have htv : w.v t = (p.val : ℝ)^n := by rw [map_pow, map_inv₀, World.v_p, inv_inv]
  have ht : 2 ≤ w.v t := by
    have : (2 : ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
    rw [htv]
    exact this.trans (le_self_pow₀ (by linarith) hn.ne')
  have htfix (g : AutC) : g t = t := by simp [t]
  obtain ⟨P,hP,hx⟩ := E.T.x_surj (t^2)
  refine ⟨P, ?_, ?_⟩
  · have pt (g : AutC) : E.auto g P = P ∨ E.auto g P = -P :=
      (E.T.x_eq_iff (by simpa) hP).mp (by rw [E.auto_x, hx, map_pow, htfix])
    have ha : P ∈ Algebraic E :=
      algebraic_of_finite_orbit (Set.toFinite {P,-P}) (fun g _ => pt g)
    have htalg : t ∈ alg := alg.pow_mem (alg.inv_mem (alg.natCast_mem _)) n
    intro g hg
    rcases pt g with h|h
    · exact h
    have hy := E.on hP
    rw [hx] at hy
    exfalso
    apply impossible_y w _ _ _ _ ht hy
    have hh : w.v (g (t^3 + E.T.y P)) = w.v (t^3 + E.T.y P) := hg.pad_norm (alg_le_padAlg e
      (alg.add_mem (alg.pow_mem htalg 3) (mem_defined.mp ha).2))
    rw [map_add g, map_pow g t 3, htfix, ← E.auto_y, h, Theta.y_neg] at hh
    exact hh
  · rw [inv_pow, ← htv]
    have hr := E.rho_x w hP
    rw [hx] at hr
    change E.rho w P = _
    mist only [hr,ht]

end OAI.NumberTheory.ShaFiniteness
