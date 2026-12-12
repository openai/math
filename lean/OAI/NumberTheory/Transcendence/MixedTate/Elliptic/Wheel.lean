module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Fay
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CycleSpec

/-!
# Wheel identity

We have `m+1` vertices. Draw a directed cycle with one edge ending at
each vertex, and assign a position in `ℂ` to each vertex. The Kronecker
weight is the product over the edges with edge displacements as first
argument and a common parameter `-w` as second argument.

The derivative in `w` of the sum of these weights over all such cycles
is the `m`-th derivative of Weierstrass P, if `m` is positive. We only
need a family of `m!` cycles for which this formula holds.

We prove it here, and also provide a related determinant calculation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Wheel

open Filter Topology UpperHalfPlane PeriodPair

abbrev Node (m : ℕ) := Fin (m+1)
abbrev Index (m : ℕ) := Equiv.Perm (Fin m)

variable {m : ℕ}

def extend (f : Node m → Node m) (k : Node m) : Node (m+1) → Node (m+1) :=
  Fin.cases (f k).succ (fun i => if i = k then 0 else (f i).succ)

@[simp]
lemma extend_zero (f : Node m → Node m) (k : Node m) : extend f k 0 = (f k).succ := rfl

@[simp]
lemma extend_succ (f : Node m → Node m) (k i : Node m) :
    extend f k i.succ = if i = k then 0 else (f i).succ := rfl

def split (m : ℕ) : Index (m+1) ≃ Index m × Node m :=
  Fintype.equivOfCardEq (by simp [Index, Node, Fintype.card_perm, Nat.factorial_succ, mul_comm])

/-- Tail of the edge with given head. -/
def tail : {m : ℕ} → Index m → Node m → Node m
  | 0, _ => id
  | m+1, σ => extend (tail (split m σ).1) (split m σ).2

lemma tail_bijective (σ : Index m) : Function.Bijective (tail σ) := by
  apply Finite.surjective_iff_bijective.mp
  induction m with
  | zero => simp [tail, Function.surjective_id]
  | succ m ih =>
    rw [tail]
    obtain ⟨ρ,k⟩ := split m σ
    refine Fin.cases ?_ fun j => ?_
    · exact ⟨k.succ, by simp⟩
    · obtain ⟨i,rfl⟩ := ih ρ j
      by_cases h : i = k
      · exact ⟨0, by simp [h]⟩
      · exact ⟨i.succ, by simp [h]⟩

lemma tail_ne (hm : m ≠ 0) (σ : Index m) (i : Node m) : tail σ i ≠ i := by
  induction m with
  | zero => contradiction
  | succ m ih =>
    rw [tail]
    obtain ⟨ρ,k⟩ := split m σ
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · by_cases h : j = k
      · simp [h, Ne.symm (Fin.succ_ne_zero k)]
      · have hm' : m ≠ 0 := by rintro rfl; exact h (Subsingleton.elim (α := Fin 1) _ _)
        simp [h, ih hm']

lemma tail_connected (σ : Index m) (v : Node m → ℂ)
    (h : ∀ i, v i = v (tail σ i)) : ∀ i, v i = v 0 := by
  induction m with
  | zero => exact fun _ => congrArg v (Subsingleton.elim (α := Fin 1) _ _)
  | succ m ih =>
    rw [tail] at h
    generalize split m σ = e at h
    obtain ⟨ρ,k⟩ := e
    have h0 : v 0 = v (tail ρ k).succ := h 0
    have h' i : v i.succ = v (tail ρ i).succ := by
      rw [h, extend_succ]
      dsimp
      split
      · subst i; exact h0
      · rfl
    have hh := ih ρ (fun i => v i.succ) h'
    exact Fin.cases rfl fun i => (hh i).trans ((hh (tail ρ k)).symm.trans h0.symm)

lemma sum_tail (σ : Index m) (v : Node m → ℂ) :
    ∑ i, v (tail σ i) = ∑ i, v i := (Equiv.ofBijective _ (tail_bijective σ)).sum_comp _

def edge (x : Node m → ℂ) (σ : Index m) (i : Node m) : ℂ := x i - x (tail σ i)

def Good (z : ℍ) (x : Node m → ℂ) : Prop :=
  ∀ i j, i ≠ j → x i - x j ∉ lat z

variable {z : ℍ} {x : Node m → ℂ} {w : ℂ}

lemma Good.off (hx : Good z x) (hm : m ≠ 0) (σ : Index m) (i : Node m) :
    edge x σ i ∉ lat z := hx _ _ (tail_ne hm σ i).symm

lemma Good.succ {x : Node (m+1) → ℂ} (hx : Good z x) :
    Good z (x ∘ Fin.succ) :=
  fun _ _ h => hx _ _ (Fin.succ_injective _ |>.ne h)

def A (z : ℍ) (x : Node m → ℂ) (w : ℂ) : ℂ :=
  ∑ σ, ∏ i, kron z (edge x σ i) (-w)

lemma A_base {x : Node 1 → ℂ} (hx : Good z x) (hw : w ∉ lat z) :
    A z x w = ℘[stdPair z] w - ℘[stdPair z] (x 0 - x 1) := by
  rw [A, Fintype.sum_unique, Fin.prod_univ_two]

  generalize (default : Index 1) = σ
  have e0 := tail_ne (m := 1) one_ne_zero σ 0
  have e1 := tail_ne (m := 1) one_ne_zero σ 1
  have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rw [edge, edge, show tail σ 0 = 1 from (two _).resolve_left e0,
    show tail σ 1 = 0 from (two _).resolve_right e1,
    ← neg_sub (x 0) (x 1), Kron.prod_neg (hx _ _ (by decide)) (off_neg hw), weierstrassP_neg]

/-- First-variation of a product. -/
def δ (V U : Node m → ℂ) : ℂ :=
  ∑ i, V i * ∏ j ∈ Finset.univ.erase i, U j

def B (z : ℍ) (x : Node m → ℂ) (w : ℂ) : ℂ :=
  ∑ σ, δ (fun i => -Kron.d z (edge x σ i) (-w)) (fun i => kron z (edge x σ i) (-w))


lemma deriv_A (hm : m ≠ 0) (hx : Good z x) (hw : w ∉ lat z) :
    deriv (A z x) w = B z x w := by
  refine (HasDerivAt.fun_sum (fun σ _ => ?_)).deriv
  have hd i : HasDerivAt (fun t => kron z (edge x σ i) (-t))
      (-Kron.d z (edge x σ i) (-w)) w := by
    simpa using! (Kron.hasDeriv (hx.off hm σ i) (off_neg hw)).comp w (hasDerivAt_id' w).neg
  simpa only [δ, smul_eq_mul, mul_comm] using
    (HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => hd i))

lemma A_succ {x : Node (m+1) → ℂ} (hm : m ≠ 0) (hx : Good z x) (hw : w ∉ lat z) :
    A z x w = B z (x ∘ Fin.succ) w := by
  rw [A, B, ← (split m).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => ?_
  let y := x ∘ Fin.succ
  let U i := kron z (edge y σ i) (-w)
  let V i := -Kron.d z (edge y σ i) (-w)
  let g i := x 0 - y i
  have hg i : g i ∉ lat z := hx _ _ (Fin.succ_ne_zero i).symm

  calc
    _ = ∑ i, ((L z (g (tail σ i)) - L z (g i)) * (∏ j, U j) +
        V i * ∏ j ∈ Finset.univ.erase i, U j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have he : g (tail σ i) + -g i = edge y σ i := by unfold g edge; abel
      have hk := Kron.insert (hg (tail σ i)) (off_neg (hg i))
        (by rw [he]; exact hx.succ.off hm σ i) (off_neg hw)
      rw [he, L_neg (hg i)] at hk

      let e := edge x ((split m).symm (σ, i))
      have h₀ : e 0 = g (tail σ i) := by simp [e, edge, tail, g, y]
      have h₁ : e i.succ = -g i := by simp [e, edge, tail, g, y]
      have hp : ∏ j ∈ Finset.univ.erase i, kron z (e j.succ) (-w) =
          ∏ j ∈ Finset.univ.erase i, U j := by
        refine Finset.prod_congr rfl fun j hj => ?_
        simp [U, e, y, edge, tail, (Finset.mem_erase.mp hj).1]

      change ∏ j, kron z (e j) (-w) = _
      rw [Fin.prod_univ_succ, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        h₀, h₁, hp, ← mul_assoc, hk,
        ← Finset.mul_prod_erase _ U (Finset.mem_univ i)]
      unfold U V
      ring
    _ = δ V U := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
        sum_tail σ (fun i => L z (g i)), sub_self, zero_mul, zero_add]
      rfl

/-- The wheel identity. -/
lemma B_formula (hm : m ≠ 0) (hx : Good z x) (hw : w ∉ lat z) :
    B z x w = iteratedDeriv m ℘[stdPair z] w := by
  induction m generalizing w with
  | zero => contradiction
  | succ m ih =>
    rw [← deriv_A hm hx hw]
    by_cases h : m = 0
    · subst m
      have he : A z x =ᶠ[𝓝 w] (fun t => ℘[stdPair z] t - ℘[stdPair z] (x 0 - x 1)) :=
        (off_lat hw).mono fun _ => A_base hx
      change _ = iteratedDeriv 1 _ _
      rw [iteratedDeriv_one, he.deriv_eq, deriv_sub_const]
    rw [iteratedDeriv_succ]
    exact EventuallyEq.deriv_eq ((off_lat hw).mono fun _ ht =>
      (A_succ h hx ht).trans (ih h hx.succ ht))

/-! ### Determinant calculation -/

open Matrix


variable (σ : Index m) (V U : Node m → ℂ)

def mat : Matrix (Node m) (Node m) ℂ := of fun i j =>
  (if j = 0 then V i else 0) + U i *
    ((if i = 0 then 0 else if j = i then 1 else 0) -
     (if tail σ i = 0 then 0 else if j = tail σ i then 1 else 0))

lemma mat_mulVec (v : Node m → ℂ) (i : Node m) :
    (mat σ V U *ᵥ v) i = V i * v 0 + U i * edge (vertex v) σ i := by
  have h k : (∑ j, (if k = 0 then (0 : ℂ) else if j = k then 1 else 0) * v j) =
      vertex v k := by by_cases hk : k = 0 <;> simp [hk, vertex, ite_mul]
  simp only [mat, mulVec, dotProduct, of_apply, add_mul, Finset.sum_add_distrib,
    mul_assoc, sub_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, h]
  simp [edge, ite_mul]

def minor : Matrix (Node m) (Node m) ℂ := mat σ (fun i => if i = 0 then 1 else 0) 1

lemma minor_sum (v : Node m → ℂ) :
    ∑ i, (minor σ *ᵥ v) i = v 0 := by
  simp [minor, mat_mulVec, edge, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul, sum_tail]

lemma minor_ne : (minor σ).det ≠ 0 := by
  intro he
  obtain ⟨v,hv,h⟩ := exists_mulVec_eq_zero_iff.mpr he
  have h0 : v 0 = 0 := by simpa [h] using (minor_sum σ v).symm
  have he' : vertex v = v := funext fun i => by by_cases hi : i = 0 <;> simp [vertex, hi, h0]
  have hf : ∀ i, v i = v (tail σ i) := fun i => by
    simpa [minor, mat_mulVec, h0, he', edge, sub_eq_zero] using congrFun h i
  exact hv (funext fun i => (tail_connected σ v hf i).trans h0)

lemma minor_fixed (τ : ℂ ≃+* ℂ) : τ (minor σ).det = (minor σ).det := by
  rw [τ.map_det]
  congr 1
  ext i j
  change τ (minor σ i j) = _
  simp [minor, mat, apply_ite τ]

lemma minor_cramer (v : Node m → ℂ) :
    (minor σ).cramer v 0 = (minor σ).det * ∑ i, v i := by
  rw [← minor_sum σ ((minor σ).cramer v), mulVec_cramer]
  simp [Finset.mul_sum]

lemma mat_eq :
    mat σ V U = (diagonal U * minor σ).updateCol 0 V := by
  ext i j
  by_cases hj : j = 0
  · subst j
    have h (k : Node m) : (if k = 0 then (0 : ℂ) else if 0 = k then 1 else 0) = 0 := by
      split
      · rfl
      · exact ite_eq_right (Ne.symm (by assumption))
    simp [mat, h]
  · simp [hj, minor, mat]

lemma mat_det : (mat σ V U).det = (minor σ).det * δ V U := by
  rw [mat_eq, ← cramer_apply, cramer_eq_adjugate_mulVec, adjugate_mul_distrib,
    ← mulVec_mulVec, ← cramer_eq_adjugate_mulVec, minor_cramer, adjugate_diagonal]
  simp only [mulVec_diagonal, δ, mul_comm]

lemma wheel_det (v : Node m → Node m → ℂ) :
    (of fun i j => V i * v j 0 + U i * edge (vertex (v j)) σ i).det =
      (minor σ).det * δ V U * (of fun i j => v j i).det := by
  rw [← mat_det, ← det_mul]
  refine congrArg det ?_
  ext i j
  exact (mat_mulVec σ V U (v j) i).symm

lemma δ_scale (a : ℂ) : δ (fun i => a * V i) U = a * δ V U := by
  simp [δ, mul_assoc, ← Finset.mul_sum]

lemma δ_zero (V U : Node 0 → ℂ) : δ V U = V 0 := by
  rw [δ, show (Finset.univ : Finset (Node 0)) = {0} by decide]
  simp

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Wheel
