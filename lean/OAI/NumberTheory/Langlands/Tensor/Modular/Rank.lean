module

public import OAI.NumberTheory.Langlands.Tensor.Trans

/-!
# Boolean relative rank

Express demand as linear combination of few restrictions from supply,
using only Boolean gates. Also approximate version.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Modular

variable {X K α β γ δ : Type} [Field K]

/-- Demand `t` on A from supply `u` on B, exact, with cost r. -/
def Rank (A : Format X α) (t : α → K) (B : Format X β) (u : β → K) (r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (g : ι → Gates B A K) (z : ι → K),
    Fits ι r ∧ (∀ i, (g i).Boolean) ∧ t = ∑ i, z i • (g i).apply u

/-- As Rank but allowing approximation. -/
def SoftRank (A : Format X α) (t : α → K) (B : Format X β) (u : β → K)
    (d r : ℝ) : Prop :=
  ∃ v : α → K, Rank A v B u r ∧ ∀ i, Error (t i - v i) d

variable {A : Format X α} {B : Format X β} {C : Format X γ} {D : Format X δ}
  {t : α → K} {u : β → K} {v : γ → K} {w : δ → K}
  {d e r s : ℝ}

theorem Rank.soft (h : Rank A t B u r) : SoftRank A t B u d r :=
  ⟨_, h, fun _ => by rw [sub_self]; exact .zero⟩

namespace Rank

theorem zero : Rank A 0 B u r :=
  ⟨Empty, inferInstance, Empty.elim, Empty.elim, .empty, fun i => i.elim, by simp⟩

theorem mono (h : Rank A t B u r) (le : r ≤ s) : Rank A t B u s := by
  obtain ⟨ι, _, g, z, hr, hg, he⟩ := h
  exact ⟨ι, inferInstance, g, z, hr.mono le, hg, he⟩

theorem smul (h : Rank A t B u r) (c : K) : Rank A (c • t) B u r := by
  obtain ⟨ι, _, g, z, hr, hg, rfl⟩ := h
  exact ⟨ι, inferInstance, g, fun i => c * z i, hr, hg,
    by simp [Finset.smul_sum, mul_smul]⟩

theorem gate (g : Gates B A K) (h : g.Boolean) : Rank A (g.apply u) B u 0 :=
  ⟨Unit, inferInstance, fun _ => g, fun _ => 1, .subsingleton, fun _ => h, by simp⟩

variable {ι : Type} [Fintype ι] {f : ι → α → K}

theorem sum {cost : ι → ℝ} (h : ∀ i, Rank A (f i) B u (cost i)) (le : Total cost r) :
    Rank A (∑ i, f i) B u r := by
  unfold Rank at h
  choose κ inst g z hr hg he using h
  exact ⟨Sigma κ, inferInstance, fun p => g p.1 p.2, fun p => z p.1 p.2,
    le.sigma hr, fun p => hg p.1 p.2, by simp only [he, Fintype.sum_sigma]⟩

theorem sum_const (h : ∀ i, Rank A (f i) B u r) (size : Fits ι s) :
    Rank A (∑ i, f i) B u (s+r) :=
  sum h (size.total r)

variable [Finite X] [Finite β]

theorem prod [Finite δ] (h : Rank A t B u r) (k : Rank C v D w s) :
    Rank (A.prod C) (outer t v) (B.prod D) (outer u w) (r+s) := by
  obtain ⟨I, _, g, z, hr, hg, rfl⟩ := h
  obtain ⟨J, _, g', z', hs, hg', rfl⟩ := k
  refine ⟨I × J, inferInstance, fun p => (g p.1).prod (g' p.2),
    fun p => z p.1 * z' p.2, hr.prod hs, fun p => (hg _).prod (hg' _), ?_⟩
  funext a
  simp only [Fintype.sum_prod_type, Finset.sum_apply, Pi.smul_apply, Gates.prod_apply,
    outer, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_mul_mul_comm ..

theorem any [Finite α] (hu : u ≠ 0) (size : Fits α r) : Rank A t B u r := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  obtain ⟨b, hb⟩ : ∃ i, u i ≠ 0 := by
    by_contra! he
    exact hu (funext he)
  let g (a : α) : Gates B A K := {
    val x i j := if A.key x i = A.key x a ∧ B.key x j = B.key x b then 1 else 0
    respects := by
      intro x i i' j j' hi hj
      rw [(A.key_eq ..).mpr hi, (B.key_eq ..).mpr hj] }
  have coeff (a i j) : (g a).coeff i j = if i=a ∧ j=b then 1 else 0 := by
    simp only [Gates.coeff, finprod_eq_prod_of_fintype, g, Format.key_eq]
    split
    · next h => simp [h.1, h.2]
    · next h =>
        obtain ⟨x, hx⟩ : ∃ x, ¬ (A.eqAt x i a ∧ B.eqAt x j b) := by
          by_contra! he
          exact h ⟨A.sep (fun x => (he x).1), B.sep (fun x => (he x).2)⟩
        exact Finset.prod_eq_zero (Finset.mem_univ x) (ite_eq_right hx)
  have act (a i) : (g a).apply u i = if i=a then u b else 0 := by
    by_cases hi : i=a <;> simp [Gates.apply, finsum_eq_sum_of_fintype, coeff, hi]
  refine ⟨α, inferInstance, g, fun i => t i / u b, size, ?_, ?_⟩
  · intro a x i j
    dsimp [g]
    split
    · exact .inr rfl
    · exact .inl rfl
  · funext i
    simp [act, hb]

end Rank

namespace SoftRank

theorem error (h : ∀ i, Error (t i) d) : SoftRank A t B u d r :=
  ⟨0, .zero, fun i => by simpa using h i⟩

variable [CharZero K]

theorem mono (h : SoftRank A t B u d r) (le : d ≤ e) (le' : r ≤ s) :
    SoftRank A t B u e s := by
  obtain ⟨t', hr, hd⟩ := h
  exact ⟨_, hr.mono le', fun i => (hd i).mono le⟩

variable {ι : Type} [Fintype ι] {f : ι → α → K}

theorem sum {D R : ι → ℝ} (h : ∀ i, SoftRank A (f i) B u (D i) (R i))
    (le : Total D d) (le' : Total R r) :
    SoftRank A (∑ i, f i) B u d r := by
  unfold SoftRank at h
  choose g hr hd using h
  refine ⟨_, Rank.sum hr le', fun a => ?_⟩
  rw [Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
  exact Error.sum (cost := D) (fun i _ => hd i a) le

theorem sum_const (h : ∀ i, SoftRank A (f i) B u d r) (size : Fits ι s) :
    SoftRank A (∑ i, f i) B u (s+d) (s+r) :=
  sum h (size.total d) (size.total r)

theorem add {t' : α → K} (h : SoftRank A t B u d r) (k : SoftRank A t' B u d r) :
    SoftRank A (t+t') B u (1+d) (1+r) := by
  have step (b : Bool) : SoftRank A (if b then t else t') B u d r := by
    split
    · exact h
    · exact k
  simpa using sum_const step Fits.bool

variable [Finite X] [Finite β] [Finite δ]

theorem prod (h : SoftRank A t B u d r) (k : Rank C v D w s)
    (hv : ∀ i, Bits (v i) e) :
    SoftRank (A.prod C) (outer t v) (B.prod D) (outer u w) (d+e) (r+s) := by
  obtain ⟨t', hr, hd⟩ := h
  refine ⟨_, hr.prod k, fun i => ?_⟩
  rw [outer, outer, ← sub_mul]
  exact (hd _).mul (hv _)

/-- Cash in an exact low rank on the right. If all scalings have
low soft rank on the left, then likewise for the product.
We control the right supply numerically; no bits assumption on
the right demand. -/
theorem cash (h : ∀ z : K, SoftRank A (z • t) B u d r) (k : Rank C v D w s)
    {b : ℝ} (size : Fits δ b) (hw : ∀ i, Bits (w i) e) (z : K) :
    SoftRank (A.prod C) (z • outer t v) (B.prod D) (outer u w)
      (s + (d + (b+e))) (s+r) := by
  obtain ⟨I, _, g, y, hs, hg, rfl⟩ := k
  have eq :
      z • outer t (∑ i, y i • (g i).apply w) =
      ∑ i, outer ((z*y i) • t) ((g i).apply w) := by
    funext a
    simp only [outer, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [eq]
  apply sum_const _ hs
  intro i
  simpa only [add_zero] using
    (h (z*y i)).prod (Rank.gate (u := w) (g i) (hg i)) ((hg i).apply_bits size hw)

end SoftRank
end OAI.NumberTheory.Langlands.Tensor.Modular
