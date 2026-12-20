module

public import OAI.NumberTheory.RankCircuits.Spectral.Exterior.Descent

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral.Exterior

open EC Matrix

variable {ι : Type*} [Fintype ι] {T : Theta}

section Glue

variable {D : Matrix ι ι ℤ} {z : ι → Z}
    {v w : ι → ℤ} {c : ℤ}
    (sym : D.IsSymm) (dw : D *ᵥ w = c • v)

include sym dw in
private theorem dot_zero {b} (hb : v ⬝ᵥ b = 0) : (D *ᵥ b) ⬝ᵥ w = 0 := by
  rw [swap b w D sym, dw, smul_dotProduct, hb, smul_zero]

include dw in
private theorem pair_zero {y : ι → Z} (hy : pair v y = 0) : pair (D *ᵥ w) y = 0 := by
  rw [dw, pair_smul_left, hy, smul_zero]

private def Side (T : Theta) (D : Matrix ι ι ℤ) (z : ι → Z)
    (v : ι → ℤ) (f : (ι → Z) → ℂ) : Prop :=
  ∀ b, v ⬝ᵥ b = 0 → ∀ y, pair v y = 0 →
    T.Sec ((D *ᵥ b) ⬝ᵥ b) (pair b z + pair (D *ᵥ b) y) (cut D f b y)

-- First show line restriction for a compatible product f(y)g(u).
include sym dw in
private theorem join
    {f : (ι → Z) → ℂ} {g : Z → ℂ}
    (hf : Side T D z v f)
    (hg : T.Sec ((D *ᵥ w) ⬝ᵥ w) (pair w z) g)
    {b} (hb : v ⬝ᵥ b = 0) (k : ℤ) {y} (hy : pair v y = 0) (u : Z) :
    let a := b + k • w
    let x := y + tens w u
    T.Sec ((D *ᵥ a) ⬝ᵥ a) (pair a z + pair (D *ᵥ a) x)
      (fun t => f (y + tens b t) * g (u + k • t) * phase (pair (D *ᵥ a) x) t) := by
  dsimp only
  have pp :
      pair (D *ᵥ (b + k • w)) (y + tens w u) =
        pair (D *ᵥ b) y + k • (((D *ᵥ w) ⬝ᵥ w) • u) := by
    rw [mulVec_add, mulVec_smul, pair_add_left, pair_smul_left,
      pair_add_right, pair_tens, dot_zero sym dw hb, zero_smul, add_zero,
      pair_add_right, pair_zero dw hy, zero_add, pair_tens]
  rw [pp]
  refine (((hf b hb y hy).mul ((hg.translate u).pull k)).adjust ?_ ?_).congr fun t => ?_
  · simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, swap w b D sym, dot_zero sym dw hb]
    ring
  · rw [smul_add, pair_add_left, pair_smul_left]
    abel
  · rw [add_comm u, cut, phase.add_left,
      phase.zsmul_right, ← phase.zsmul_left]
    ring

private def foot (n : ℕ) (v : ι → ℤ) (x : ι → Z) :=
  Z.frac n (pair v x)

private theorem rem {n : ℕ} [NeZero n] (vw : v ⬝ᵥ w = n) (x : ι → Z) :
    pair v (x - tens w (foot n v x)) = 0 := by
  rw [pair_sub_right, pair_tens, vw, natCast_zsmul, foot, Z.nsmul_frac, sub_self]

include sym dw in
private theorem glue {n : ℕ} [NeZero n] (vw : v ⬝ᵥ w = n)
    {f : (ι → Z) → ℂ} {g : Z → ℂ}
    (hf : Side T D z v f)
    (hg : T.Sec ((D *ᵥ w) ⬝ᵥ w) (pair w z) g) :
    Loose T n D z (fun x => f (x - tens w (foot n v x)) * g (foot n v x)) := by
  intro a x
  have hb : v ⬝ᵥ ((n:ℤ) • a - (v ⬝ᵥ a) • w) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, vw, smul_eq_mul,
      mul_comm, smul_eq_mul, sub_self]
  have h := join sym dw hf hg hb (v ⬝ᵥ a) (rem vw x) (foot n v x)
  dsimp only at h
  rw [sub_add_cancel, sub_add_cancel, mulVec_smul, smul_dotProduct,
      dotProduct_smul, pair_smul_left, pair_smul_left, ← smul_add] at h
  refine (h.adjust (by rw [smul_eq_mul, smul_eq_mul, sq, mul_assoc]) rfl).congr fun t => ?_
  have e : foot n v (x + tens a ((n:ℤ) • t)) = foot n v x + (v ⬝ᵥ a) • t := by
    rw [foot, foot, pair_add_right, pair_tens, map_add, smul_comm, natCast_zsmul, Z.frac_nsmul]
  simp only [cut, e]
  rw [phase.zsmul_right, phase.zsmul_left, tens_sub_left, tens_smul, tens_smul, tens_add_right]
  congr 3
  abel

variable {d : ℤ} {r : Z} {F : (ι → Z) → ℂ}
    (hF : Sec T (d • vecMulVec v v + D) (tens v r + z) F)

include sym dw hF in
private theorem side_sample (u : Z) :
    Side T D z v (fun y => F (y + tens w u)) := by
  intro b hb y _
  have e : (d • vecMulVec v v + D) *ᵥ b = D *ᵥ b := by
    rw [add_mulVec, smul_mulVec, outer, hb, zero_smul, smul_zero, zero_add]
  have pp : pair (D *ᵥ b) (y + tens w u) = pair (D *ᵥ b) y := by
    rw [pair_add_right, pair_tens, dot_zero sym dw hb, zero_smul, add_zero]
  have h := hF b (y + tens w u)
  rw [e, pair_add_right b, pair_tens, dotProduct_comm b, hb, zero_smul, zero_add, pp] at h
  refine h.congr fun t => ?_
  simp only [cut, e, pp]
  rw [add_right_comm]

include dw hF in
private theorem fiber {m} (vw : v ⬝ᵥ w = m) {y} (hy : pair v y = 0) :
    T.Sec (m^2 * d + ((D *ᵥ w) ⬝ᵥ w)) (m • r + pair w z)
      (fun u => F (y + tens w u)) := by
  have e : pair ((d • vecMulVec v v + D) *ᵥ w) y = 0 := by
    rw [add_mulVec, smul_mulVec, outer, pair_add_left, pair_smul_left,
      pair_smul_left, pair_zero dw hy, hy, smul_zero, smul_zero, add_zero]
  have eq : (((d • vecMulVec v v + D) *ᵥ w) ⬝ᵥ w) = m^2 * d + ((D *ᵥ w) ⬝ᵥ w) := by
    rw [add_mulVec, smul_mulVec, outer, add_dotProduct, smul_dotProduct,
      smul_dotProduct, vw, smul_eq_mul, smul_eq_mul]
    ring
  have h := hF w y
  rw [eq, e, add_zero, pair_add_right, pair_tens, dotProduct_comm w, vw] at h
  exact h.congr fun u => by simp only [cut, e, phase.zero_left, mul_one]

include sym dw hF in
theorem fiber_trick {s t : Z → ℂ} (hs : T.Sec d r s) (ht : T.Sec d r t)
    (cover : ∀ x, s x ≠ 0 ∨ t x ≠ 0) (hd : 0 < d)
    {n : ℕ} (hn : n ≠ 0) (vw : v ⬝ᵥ w = n)
    (deep : (n:ℤ)^2 * d < ((D *ᵥ w) ⬝ᵥ w)) :
    ∃ U V, Sec T D z U ∧ Sec T D z V ∧
      F = (fun x => s (pair v x)) * U + (fun x => t (pair v x)) * V := by
  let : NeZero n := ⟨hn⟩
  have pos : 0 < (n:ℤ)^2 * d := by positivity
  obtain ⟨u, b, hb, interp⟩ := T.interpolation ((n:ℤ) • r + pair w z)
    (add_pos pos (pos.trans deep))
  choose b₁ b₂ h₁ h₂ e using fun i =>
    Theta.pencil_trick (hs.pull n) (ht.pull n) (fun x => cover _) pos deep.le
      (fun e => (deep.ne' e).elim) (hb i)
  refine descent hn sym (sec_pull v hs) (sec_pull v ht) hF
    (Loose.sum (s := Finset.univ) (fun i _ =>
      glue sym dw vw (side_sample sym dw hF (u i)) (h₁ i)))
    (Loose.sum (s := Finset.univ) (fun i _ =>
      glue sym dw vw (side_sample sym dw hF (u i)) (h₂ i))) ?_
  funext x
  have h := interp _ (fiber dw hF vw (rem vw x)) (foot n v x)
  rw [sub_add_cancel] at h
  rw [h, Pi.add_apply, Pi.mul_apply, Pi.mul_apply,
      Finset.sum_apply, Finset.sum_apply, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ef : (n:ℤ) • foot n v x = pair v x := by
    rw [foot, natCast_zsmul, Z.nsmul_frac]
  rw [e, ef]
  ring

end Glue

end OAI.NumberTheory.RankCircuits.Spectral.Exterior
