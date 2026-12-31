module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tori.Reflex
public import OAI.NumberTheory.Langlands.SinglePrimeIdele
public import OAI.Algebra.Langlands.AlgPerm

/-! Local formula for a displacement by complete turns. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Tori

open Algebra.Langlands

lemma osum_natCast {G : Type*} [AddCommGroup G] (f : ℤ → G) (n : ℕ) :
    osum f n = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp [osum_zero]
  | succ n ih => rw [Nat.cast_succ, osum_add_one, ih, Finset.sum_range_succ]

lemma total_turns {Emb : Type} {n : ℕ} (θ : Equiv.Perm Emb) (m : ℕ)
    (hm : θ ^ m = 1) (a : Cochar n Emb) (t : ℤ) :
    osum (fun k => shift (θ ^ k) a) (m*t) =
      t • (∑ k ∈ Finset.range m, shift (θ ^ k) a) := by
  let f : ℤ →+ Cochar n Emb := {
    toFun := fun t => osum (fun k => shift (θ ^ k) a) (m*t)
    map_zero' := by simp [osum_zero]
    map_add' := by
      intro i j
      simp only [mul_add, osum_add]
      simp only [zpow_add, zpow_mul, zpow_natCast, hm, one_zpow, one_mul]
  }
  have h : f t = t • f 1 := by rw [←map_zsmul, zsmul_one, Int.cast_id]
  simpa [f, osum_natCast] using h

variable {F E Leg : Type} {n : ℕ} [Field F] [NumberField F] [Field E] [NumberField E]
variable [IsGalois ℚ E] [ReflexLaws] {p : Nat.Primes} (v : AbovePrime E p)

lemma reflex_atom (hv : v.val.ramIdx ℚ = 1)
    (a : Cochar n (F →ₐ[ℚ] E)) (σ : F →ₐ[ℚ] E) (j : Fin n) :
    Idele.eval v.val.toPlace (Idele.map σ.toRingHom (reflex a v.atom j)) =
      v.pUnit ^ (∑ k ∈ Finset.range (v.val.inertiaDeg ℚ),
        shift ((algPerm F (v.val.arFrob ℚ)) ^ k) a σ j) := by
  rw [ReflexLaws.map_reflex, AbovePrime.eval_atom _ _ hv _ 1 (one_smul _ _)]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_one, ←map_pow, shift_apply]
  rfl

variable [Fintype Leg]
variable (η : Leg → Cochar n (F →ₐ[ℚ] E)) (t : Leg → ℤ)

omit [IsGalois ℚ E] [ReflexLaws] in
lemma translate_atom :
    translate η (fun i => v.atom ^ (-t i)) = ∏ i, (reflex (η i) v.atom) ^ t i := by
  simp [translate_apply, reflex_neg]

theorem atom_here (hv : v.val.ramIdx ℚ = 1)
    (σ : F →ₐ[ℚ] E) (j : Fin n) :
    Idele.eval v.val.toPlace (Idele.map σ.toRingHom
      (translate η (fun i => v.atom ^ (-t i)) j)) =
      v.pUnit ^ (disp η (algPerm F (v.val.arFrob ℚ))
        (fun i => v.val.inertiaDeg ℚ * t i) σ j) := by
  have hm : algPerm F (v.val.arFrob ℚ) ^ v.val.inertiaDeg ℚ = 1 := by
    rw [←map_pow, ← v.order_arFrob hv, pow_orderOf_eq_one, map_one]
  simp only [translate_atom, Finset.prod_apply, Pi.pow_apply, map_prod, map_zpow, reflex_atom _ hv,
    disp, total_turns _ _ hm, Finset.sum_apply, Pi.smul_apply]
  symm
  rw [zpow_finset_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [smul_eq_mul, mul_comm (t i), zpow_mul]

theorem atom_away (w : Place E)
    (hw : ∀ θ : Gal(E/ℚ), Idele.eval w (Idele.map θ.toRingHom v.atom) = 1)
    (σ : F →ₐ[ℚ] E) (j : Fin n) :
    Idele.eval w (Idele.map σ.toRingHom
      (translate η (fun i => v.atom ^ (-t i)) j)) = 1 := by
  simp only [translate_atom, Finset.prod_apply, Pi.pow_apply, map_prod, map_zpow,
    ReflexLaws.map_reflex, hw, one_zpow, Finset.prod_const_one]

end OAI.NumberTheory.Langlands.LatticeModifications.Tori
