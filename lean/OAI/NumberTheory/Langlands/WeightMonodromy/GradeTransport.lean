module

public import OAI.NumberTheory.Langlands.LocalWD.Away.Realizes
public import OAI.NumberTheory.Langlands.WD.Grade
public import OAI.NumberTheory.Langlands.WD.Sub

/-!
# Transport of the Galois action to grades and monodromy coinvariants
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open LieTheory.Langlands

open Module End

variable {k : Type} [Field k] [CharZero k]

private lemma exp_mod {V : Type} [AddCommGroup V] [Module k V]
    {N : End k V} (hN : IsNilpotent N) (x : V) (S : Submodule k V)
    (h : ∀ n : ℕ, (N ^ (n+1)) x ∈ S) (t : k) :
    endExp (t • N) x - x ∈ S := by
  let := Module.compHom V (algebraMap ℚ k)
  obtain ⟨n, hn⟩ := hN.smul t
  have hn' : (t • N) ^ (n+1) = 0 := by rw [pow_succ, hn, zero_mul]
  rw [endExp_eq, IsNilpotent.exp_eq_sum hn', Finset.sum_range_succ', pow_zero,
    Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, LinearMap.add_apply, one_apply,
    add_sub_cancel_right, LinearMap.sum_apply]
  refine S.sum_mem fun i _ => ?_
  rw [smul_pow, LinearMap.smul_apply, LinearMap.smul_apply]
  exact S.smul_of_tower_mem _ (S.smul_mem _ (h i))

variable {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]

/-- For any identification via Deligne's formula (e.g., the witness to
`Realizes c V D` when V is the restriction of the Galois action),
the actual action preserves the monodromy filtration and induces the
WD action on its grades, and similarly induces that on coinvariants. -/
public theorem grade_transport {V : FRep k W} {D : WD k W} {c : W → k}
    (e : D ≃ₗ[k] V) (he : ∀ w x, V.ρ w (e x) = e (endExp (c w • D.N) (D.r.ρ w x)))
    (w : W) :
    let A (x : D) := e.symm (V.ρ w (e x))
    (∀ j (x : D.filRep j), ∃ y : D.filRep j,
      y.val = A x.val ∧ D.mkGr j y = (D.gr j).ρ w (D.mkGr j x)) ∧
    (∀ x, D.coinvProjection (A x) = D.coinv.ρ w (D.coinvProjection x)) := by
  intro A
  have eq (x : D) : A x = endExp (c w • D.N) (D.r.ρ w x) :=
    (e.symm_apply_eq).mpr (he w x)
  constructor
  · intro j x
    let z := (D.filRep j).ρ w x
    have hz : z.val ∈ D.fil j := z.property
    have h : A x.val - z.val ∈ D.fil (j-1) := by
      rw [eq]
      refine exp_mod D.nilpotent z.val _ (fun n => ?_) _
      exact D.monotone_fil (by omega) (D.N_pow_mem_fil hz (n+1))
    have hy : A x.val ∈ D.fil j :=
      (D.fil j).sub_mem_iff_left hz |>.mp (D.monotone_fil (by omega) h)
    exact ⟨⟨_, hy⟩, rfl, ((D.mkGr_eq _ z).mpr h).trans
      (DFunLike.congr_fun ((D.mkGr j).isIntertwining' w) x)⟩
  · intro x
    refine Eq.trans ?_ (DFunLike.congr_fun (D.coinvProjection.isIntertwining' w) x)
    change _ = D.coinvProjection (D.r.ρ w x)
    rw [← sub_eq_zero, ← map_sub, D.coinvProjection_eq_zero, eq]
    refine exp_mod D.nilpotent _ _ (fun n => ?_) _
    rw [pow_succ']
    exact ⟨_, rfl⟩

end OAI.NumberTheory.Langlands.WeightMonodromy
