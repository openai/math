module

public import OAI.NumberTheory.Langlands.WD.CG.CGLower

/-!
# Clebsch–Gordan for strings: constructing the chains
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD.CG

open WeilDegree

variable (k W : Type) [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W] (m n a : ℕ)

open scoped TensorProduct

def coeff (i : Fin (m + 1)) (j : Fin (n + 1)) : T k W m n →ₗ[k] k :=
  (TensorProduct.lid k k).toLinearMap ∘ₗ TensorProduct.map (proj k W m i) (proj k W n j)

theorem coeff_v (i : Fin (m + 1)) (j : Fin (n + 1)) (s t : ℕ) :
    coeff k W m n i j (v k W m n s t) =
      (if i.val = s then 1 else 0) * if j.val = t then 1 else 0 := by
  change TensorProduct.lid k k (TensorProduct.map (proj k W m i) (proj k W n j)
    (e k W m s ⊗ₜ[k] e k W n t)) = _
  rw [TensorProduct.map_tmul, proj_e, proj_e]
  rfl

def tail (r : ℕ) : T k W m n :=
  ∑ i ∈ Finset.range (r + 1), (-1 : k) ^ i • v k W m n (m - a + i) (n - i)

theorem tail_ne_zero : tail k W m n a a ≠ 0 := by
  let l := coeff k W m n ⟨m - a, by omega⟩ (Fin.last n)
  have hl : l (tail k W m n a a) = 1 := by
    rw [tail, map_sum, Finset.sum_eq_single 0]
    · simp [l, coeff_v]
    · intro i _ hi
      dsimp only [l]
      rw [map_smul, coeff_v, ite_eq_right (by simp; omega), zero_mul, smul_zero]
    · simp
  intro he
  rw [he, map_zero] at hl
  exact zero_ne_one hl

set_option backward.isDefEq.respectTransparency.types false in
theorem N_tail (r : ℕ) (hr : r ≤ n) :
    (T k W m n).N (tail k W m n a r) =
      (-1 : k) ^ r • v k W m n (m - a + r + 1) (n - r) := by
  induction r with
  | zero =>
    have : v k W m n (m - a) (n + 1) = 0 := by
      rw [v, e_of_lt _ _ n (by omega), map_zero]
    simp [tail, N_v, this]
  | succ r ih =>
    rw [tail, Finset.sum_range_succ, ← tail, map_add, ih (by omega), map_smul, N_v,
      show n - (r + 1) + 1 = n - r by omega, add_assoc (m - a) r 1,
      smul_add, add_left_comm, pow_succ, mul_neg_one, neg_smul, neg_smul,
      add_neg_cancel, add_zero]

theorem has_head (ha : a ≤ min m n) :
    ∃ y, Level k W m n a y ∧
      ((T k W m n).N ^ (m + n - 2 * a + 1)) y = 0 ∧
      ((T k W m n).N ^ (m + n - 2 * a)) y ≠ 0 := by
  have h : Level k W m n ((m : ℤ) + n - a) (tail k W m n a a) := by
    unfold tail
    refine Finset.sum_induction _ _ (fun _ _ => Level.add) Level.zero ?_
    intro i hi
    rw [Finset.mem_range] at hi
    exact .smul _ (.gen _ _ (by omega))
  have hk : (T k W m n).N (tail k W m n a a) = 0 := by
    rw [N_tail _ _ _ _ _ _ (by omega), v, e_of_lt _ _ m (by omega), map_zero,
      LinearMap.zero_apply, smul_zero]
  rw [show (a : ℤ) = (m : ℤ) + n - a - ((m + n - 2 * a : ℕ) : ℤ) by omega]
  exact h.has_head hk (tail_ne_zero k W m n a) _ (by omega)

def line : FRep k W := (1 : FRep k W).tateWeil a

def term : WD k W :=
  string (line k W a) (FRep.openKer_one.tateWeil _) (m + n - 2 * a)

theorem injection (ha : a ≤ min m n) :
    ∃ f : (term k W m n a).Hom (T k W m n), Function.Injective f := by
  obtain ⟨y, hy, hz, hn⟩ := has_head k W m n a ha
  let l : (line k W a).Hom (T k W m n).r :=
    FRep.Hom.mk' _ _ (LinearMap.toSpanSingleton k _ y) (by
      intro g (x : k)
      change ((1 : FRep k W).tateWeil a).ρ g x • y = (T k W m n).r.ρ g ((x : k) • y)
      rw [map_smul, hy.ρ, FRep.tateWeil_apply]
      change (((q W : k) ^ deg g) ^ (a : ℤ) * x) • y = _
      rw [smul_smul, mul_comm])
  unfold term
  refine ⟨fromString (line k W a) _ _ (T k W m n) l ?_, ?_⟩
  swap
  · apply Hom.injective_string
    intro (x : k) (z : k) he
    beta_reduce at he
    erw [fromString_gen, fromString_gen] at he
    change ((T k W m n).N ^ _) ((x : k) • y) =
      ((T k W m n).N ^ _) ((z : k) • y) at he
    rw [map_smul, map_smul] at he
    exact smul_left_injective k hn he
  · intro (x : k)
    change ((T k W m n).N ^ _) ((x : k) • y) = _
    rw [map_smul, hz, smul_zero]

theorem frob_tail (ha : a ≤ min m n) (x : term k W m n a)
    (hx : (term k W m n a).N x = 0) :
    (term k W m n a).r.ρ (frob W) x = (q W : k) ^ (m + n - a) • x := by
  let X := line k W a
  let hX : X.OpenKer := FRep.openKer_one.tateWeil _
  let d := m + n - 2 * a
  obtain ⟨y, rfl⟩ : ∃ y, gen X hX d d y = x := by
    obtain ⟨y, he⟩ := EquivLike.surjective (kerString X hX d).symm ⟨x, hx⟩
    exact ⟨y, congrArg Subtype.val he⟩
  change (string X hX d).r.ρ (frob W) (gen X hX d d y) =
    (q W : k) ^ (m + n - a) • gen X hX d d y
  have hy : X.ρ (frob W) y = (q W : k) ^ a • y := by
    unfold X line
    erw [FRep.tateWeil_apply, deg_frob, zpow_one, zpow_natCast]
    rfl
  rw [ρ_gen, hy, deg_frob, zpow_one, smul_smul, ← pow_add,
    show d + a = m + n - a by unfold d; omega, map_smul]

end OAI.NumberTheory.Langlands.WD.CG
