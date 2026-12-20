module
public import OAI.NumberTheory.ShaAV.Torus.API
public import OAI.NumberTheory.ShaAV.Twist.AV

/-!
# Division preserves algebraicity

Use finiteness of torsion to check finiteness of a Galois orbit.
-/

public section

namespace SAV.AV

open OAI.NumberTheory.ShaFiniteness

variable [TorusKit] (X : AV) [X.Algebraic] {x : X} {n : ℕ}

theorem alg_of_nsmul (hn : 0 < n) (hx : X.Rat alg (n • x)) : X.Rat alg x := by
  obtain ⟨F, _, d⟩ := Algebraic.exists_defined (X := X)
  haveI : NeZero n := ⟨hn.ne'⟩
  apply (X.auto_smooth_iff d).mp
  apply X.auto_modest d
  refine (Set.finite_range (fun y : X.torsion n => y.val + x)).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  have : (X.auto d).act g x - x ∈ X.torsion n := by
    rw [mem_torsion, smul_sub, ← (X.auto d).act_nsmul, sub_eq_zero]
    exact hx.act hg
  exact ⟨⟨_, this⟩, sub_add_cancel ..⟩

theorem alg_torsion (hn : 0 < n) (hx : n • x = 0) : X.Rat alg x := by
  obtain ⟨F, _, d⟩ := Algebraic.exists_defined (X := X)
  apply X.alg_of_nsmul hn
  rw [hx]
  exact (d.mono (le_alg F)).rat_zero

theorem alg_of_finOrder (hx : IsOfFinAddOrder x) : X.Rat alg x := by
  obtain ⟨_, hn, hx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
  exact X.alg_torsion hn hx

end SAV.AV
