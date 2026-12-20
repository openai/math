module
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Abel

/-!
# Covariant integral solutions of linear equations

Used to interpolate packets over a local coefficient field.
-/

@[expose] public section
namespace SAV.Mark

variable {F : Type*} [Field F]
variable {I E : Type*} [Fintype I] [AddCommGroup E] [Module F E]

/-- Choose solutions to a finite linear system by projecting onto
independent columns. The solutions are unique for a given RHS among
vectors supported on those columns. In particular, when the set of
solutions is Galois-invariant, these particular solutions are Galois-fixed.

For a nonarchimedean absolute value one can arrange that the projector
takes integral vectors to integral vectors, so whenever an integral
solution exists these particular solutions are integral too. -/
theorem column_projector (v : AbsoluteValue F ℝ) (hv : IsNonarchimedean v)
    (L : (I → F) →ₗ[F] E) :
    ∃ P : (I → F) →ₗ[F] I → F,
      (∀ x, L (P x) = L x) ∧
      (∀ x, (∀ i, v (x i) ≤ 1) → ∀ i, v (P x i) ≤ 1) ∧
      (∀ x y, L y = L x → (∀ i, P x i = 0 → y i = 0) → y = P x) := by
  classical
  have hex : ∃ n, ∃ (s : Finset I) (P : (I → F) →ₗ[F] I → F), s.card = n ∧
      (∀ x, L (P x) = L x) ∧
      (∀ x, (∀ i, v (x i) ≤ 1) → ∀ i, v (P x i) ≤ 1) ∧
      (∀ x i, i ∉ s → P x i = 0) :=
    ⟨_, Finset.univ, LinearMap.id, rfl, fun _ ↦ rfl, fun _ h ↦ h, by simp⟩
  obtain ⟨s, P, hmin, hP, hsmall, hsupp⟩ := Nat.find_spec hex
  refine ⟨P, hP, hsmall, ?_⟩
  intro x y hy hy0
  by_contra hne
  let d := y - P x
  have hd : L d = 0 := by simp [d, hy, hP]
  have hd0 i (hi : i ∉ s) : d i = 0 := by
    have h := hsupp x i hi
    simp [d, h, hy0 i h]
  obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := Function.ne_iff.mp (sub_ne_zero.mpr hne)
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun i ↦ v (d i)) ⟨j, Finset.mem_univ _⟩
  have hk' : 0 < v (d k) := (v.pos hj).trans_le (hk j (Finset.mem_univ _))
  have hk0 : d k ≠ 0 := fun h0 ↦ by simp [h0] at hk'
  have hkS : k ∈ s := not_not.mp fun hks ↦ hk0 (hd0 k hks)

  let Q : (I → F) →ₗ[F] I → F := {
    toFun z := P z - (P z k / d k) • d
    map_add' := by simp [add_div, add_smul, add_sub_add_comm]
    map_smul' := by simp [smul_sub, smul_smul, mul_div_assoc]
  }
  apply (Finset.card_erase_lt_of_mem hkS).not_ge
  apply hmin.le.trans
  apply Nat.find_min' hex
  refine ⟨_, Q, rfl, by simp [Q, hd, hP], ?_, ?_⟩
  · intro z hz i
    change v (P z i - P z k / d k * d i) ≤ 1
    rw [sub_eq_add_neg]
    refine (hv _ _).trans (max_le (hsmall z hz i) ?_)
    rw [v.map_neg, map_mul, map_div₀, div_mul_eq_mul_div, div_le_iff₀ hk']
    exact mul_le_mul (hsmall z hz k) (hk i (Finset.mem_univ _)) (v.nonneg _) zero_le_one
  · intro z i hi
    change P z i - P z k / d k * d i = 0
    by_cases hik : i = k
    · simp [hik, hk0]
    · have : i ∉ s := fun h ↦ hi (Finset.mem_erase.mpr ⟨hik, h⟩)
      simp [hd0 i this, hsupp z i this]


/-- Integral interpolation, with quantitative avoidance. In an application:

* `L` records Taylor coefficients of a section at specified centers.
* `b` is the desired packet, one for each equation.
* `Bad` is failure of transversality for a tuple of equations.
* `u,w` are evaluation and directional derivative, in a suitable chart
  at a point of interest.

We are given that a generic tuple of sections avoids `Bad`. More precisely,
if the coefficients are parametrized by arbitrary full-rank square systems,
we can find parameters such that changing the parameters by amounts of size
less than one still avoids `Bad`.

We find sections with *exactly* the desired packets. They are quantitatively
transverse at any point where perturbations leaving the packets unchanged
can control both the evaluation and derivative. This will be useful *off*
the residue disks around our centers: in the disks themselves we will use
the prescribed packets instead.
-/
theorem avoid {D : Type*} (v : AbsoluteValue F ℝ) (hv : IsNonarchimedean v)
    (L : (I → F) →ₗ[F] E)
    (b : D → E)
    (bad : (D → I → F) → Prop)
    (G : Set (F ≃+* F))
    (π : F) (hπ : v π < 1) (hπ0 : π ≠ 0)
    (hsolve : ∀ i, ∃ x, L x = b i ∧ ∀ j, v (x j) ≤ 1)
    (hgal : ∀ σ ∈ G, ∀ i x, L x = b i → L (σ ∘ x) = b i)
    (hgeneric : ∀ (r : D → I → F) (T : (I → F) →ₗ[F] I → F),
      Function.Surjective T →
      ∃ c : D → I → F, (∀ i j, v (c i j) ≤ 1) ∧ (∀ σ ∈ G, ∀ i, σ ∘ c i = c i) ∧
        ∀ c' : D → I → F, (∀ i j, v (c' i j - c i j) < 1) → ¬ bad (fun i ↦ r i + T (c' i))) :
    ∃ t : D → I → F,
      (∀ i j, v (t i j) ≤ 1) ∧
      (∀ σ ∈ G, ∀ i, σ ∘ t i = t i) ∧
      (∀ i, L (t i) = b i) ∧
      ∀ u w : (I → F) →ₗ[F] F,
        (∀ x, (∀ j, v (x j) ≤ 1) → v (u x) ≤ 1 ∧ v (w x) ≤ 1) →
        (∃ x, (∀ j, v (x j) ≤ 1) ∧ L x = 0 ∧ u x = 1 ∧ w x = 0) →
        (∃ x, (∀ j, v (x j) ≤ 1) ∧ L x = 0 ∧ u x = 0 ∧ w x = 1) →
        (∀ s, (∀ i, u (s i) = 0 ∧ w (s i) = 0) → bad s) →
        ¬ (∀ i, v (u (t i)) < 1 ∧ v (w (t i)) < 1) := by
  obtain ⟨P, hP, hsmall, huniq⟩ := column_projector v hv L
  have hzero (x) (hx : L x = 0) : P x = 0 :=
    (huniq x 0 (by rw [hx, map_zero]) (fun _ _ ↦ rfl)).symm
  have hidem (x) : P (P x) = P x := by
    rw [← sub_eq_zero, ← map_sub]
    exact hzero _ (by rw [map_sub, hP, sub_self])
  choose s hs hs1 using hsolve

  -- Parameter change T = (1-P) + π P. Thus on ker L it is
  -- the identity; on im P the parameter contributes very little.
  let T : (I → F) →ₗ[F] I → F := {
    toFun x := x - P x + π • P x
    map_add' := by intros; simp only [map_add, smul_add]; abel
    map_smul' := by intros; simp only [map_smul, RingHom.id_apply, smul_add,
        smul_sub, smul_comm π]
  }
  have hsur : Function.Surjective T := by
    intro y
    let x := y - P y + π⁻¹ • P y
    have : P x = π⁻¹ • P y := by simp [x, hidem]
    exact ⟨x, show x - P x + π • P x = y by
      rw [this, smul_smul, mul_inv_cancel₀ hπ0, one_smul]
      dsimp [x]; abel⟩
  obtain ⟨c, hc1, hcG, hgen⟩ := hgeneric (fun i ↦ P (s i)) T hsur

  let t (i) := c i + P (s i - c i)
  have ht i : L (t i) = b i := by simp [t, hP, hs]
  refine ⟨t, ?_, ?_, ht, ?_⟩
  · intro i j
    refine (hv (c i j) (P (s i - c i) j)).trans (max_le (hc1 i j) (hsmall _ ?_ j))
    intro k
    simp only [Pi.sub_apply, sub_eq_add_neg]
    exact (hv _ _).trans (max_le (hs1 i k) ((v.map_neg _).le.trans (hc1 i k)))
  · intro σ hσ i
    rw [show t i = c i + P (s i - c i) from rfl]
    change σ ∘ t i = _
    rw [add_comm, ← sub_eq_iff_eq_add]
    refine huniq _ _ ?_ ?_
    · rw [map_sub, hgal σ hσ i _ (ht i), map_sub, hs]
    · intro j hj
      change σ (c i j + P (s i - c i) j) - c i j = 0
      rw [hj, add_zero, sub_eq_zero]
      exact congrFun (hcG σ hσ i) j

  -- The actual tuple for the genericity test, a small perturbation.
  let t' (i) := P (s i) + T (c i)
  have ht' i : t' i = t i + π • P (c i) := by
    simp only [t', t, T, LinearMap.coe_mk, AddHom.coe_mk, map_sub]; abel

  rintro u w hbound ⟨x,hx,hLx,hux,hwx⟩ ⟨y,hy,hLy,huy,hwy⟩ hbad hlt
  have prod_lt (a b : F) (ha : v a < 1) (hb : v b ≤ 1) : v (a * b) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right (v.nonneg _) hb).trans_lt ha
  have hlt' i : v (u (t' i)) < 1 ∧ v (w (t' i)) < 1 := by
    obtain ⟨bu,bw⟩ := hbound _ (hsmall _ (hc1 i))
    simp only [ht', map_add, map_smul, smul_eq_mul]
    exact ⟨(hv _ _).trans_lt (max_lt (hlt i).1 (prod_lt _ _ hπ bu)),
      (hv _ _).trans_lt (max_lt (hlt i).2 (prod_lt _ _ hπ bw))⟩
  let adj (i) := u (t' i) • x + w (t' i) • y
  have hadj i : T (adj i) = adj i := by
    have : P (adj i) = 0 := hzero _ (by simp [adj, hLx, hLy])
    simp [T, this]
  refine hgen (fun i ↦ c i - adj i) ?_ (hbad _ ?_)
  · intro i j
    rw [Pi.sub_apply, sub_right_comm, sub_self, zero_sub, v.map_neg]
    exact (hv _ _).trans_lt (max_lt (prod_lt _ _ (hlt' i).1 (hx j))
      (prod_lt _ _ (hlt' i).2 (hy j)))
  · intro i
    rw [map_sub, hadj, ← add_sub_assoc]
    change u (t' i - adj i) = 0 ∧ w (t' i - adj i) = 0
    simp [adj, hux, hwx, huy, hwy]

end SAV.Mark
