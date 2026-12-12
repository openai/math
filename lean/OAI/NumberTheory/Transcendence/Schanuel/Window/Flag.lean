module

public import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Basic

/-!
# Flag metric estimates

Abstract part of Schanuel K.4, lemma on window inequalities.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Window

open ShiftedLattice Set MeasureTheory

variable {X Y : Type*} [Lattice X] [Book X] [Lattice Y] [Book Y] {P : ℕ}

/-- Contractive decomposition of a lattice state into an ordered
family of pieces of equal weight. -/
structure Flag (I : Fin P → X → Y) : Prop where
  mono (p) : Monotone (I p)
  map_shift (p) (x) (s) : I p (shift x s) = shift (I p x) s
  vol_sum (x) : ∑ p, vol (I p x) = P * vol x

variable {I : Fin P → X → Y}

lemma Flag.strip (h : Flag I) {x y} {s} (hxy : Strip x y s) (p) :
    Strip (I p x) (I p y) s :=
  ⟨by rw [← h.map_shift]; exact h.mono p hxy.1, by rw [← h.map_shift]; exact h.mono p hxy.2⟩

lemma Flag.call_sum_le (h : Flag I) (x y : X) (s : ℝ) :
    ∑ p, call (I p x) (I p y) s ≤ P * call x y s := by
  simp only [call, gap, ← h.map_shift, Finset.sum_sub_distrib]
  rw [h.vol_sum, mul_sub, ← h.vol_sum (y ⊔ _)]
  exact sub_le_sub_right (Finset.sum_le_sum fun p _ =>
    vol_mono (sup_le (h.mono p le_sup_left) (h.mono p le_sup_right))) _

lemma Flag.vol_early (h : Flag I) (x : X) (p : Fin P)
    (hx : Antitone fun q => I q x)
    {y : Y} {R ε : ℝ} (hxy : ∀ q, Strip (I q x) y R)
    (hp : (p.val : ℝ) * (2*R) ≤ P * ε) :
    vol x ≤ vol (I p x) + ε := by
  have hP : (0:ℝ) < P := by exact_mod_cast p.pos
  apply le_of_mul_le_mul_left _ hP
  rw [← h.vol_sum, mul_add]
  calc
    _ ≤ ∑ q : Fin P, (vol (I p x) + if q ∈ Finset.Iio p then 2*R else 0) := by
      apply Finset.sum_le_sum
      intro q _
      split
      · have h := vol_mono ((hxy q).trans (hxy p).symm).1
        rwa [vol_shift, ← two_mul] at h
      next e =>
        rw [add_zero]
        exact vol_mono (hx (by simpa using e))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter,
        show (Finset.univ.filter fun q => q ∈ Finset.Iio p) = Finset.Iio p by ext; simp]
      simpa [Fin.card_Iio] using hp

variable [MetricSpace X] [Priced X]

private def both (x y : X) (s : ℝ) := 2 * (call x y s + call y x s)

private lemma cost (x y : X) :
    dist x y ^ 2 = ∫ s in Ioi 0, both x y s := by
  simp only [both, integral_const_mul]
  exact Priced.dist_sq x y

private lemma int (x y : X) : IntegrableOn (both x y) (Ioi 0) :=
  ((integrable_call x y).add (integrable_call y x)).const_mul _

lemma Flag.dist_sum_le [MetricSpace Y] [Priced Y] (h : Flag I) (x y : X) :
    ∑ p, dist (I p x) (I p y)^2 ≤ P * dist x y ^ 2 := by
  simp_rw [cost]
  rw [← integral_finsetSum _ (fun p _ => int _ _), ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun p _ => int _ _) ((int x y).const_mul _)
    (fun s => ?_)
  simp only [both, ← Finset.mul_sum, Finset.sum_add_distrib]
  linarith only [h.call_sum_le x y s, h.call_sum_le y x s]

private lemma sum_majorant {f : Fin P → ℝ} (hf : Monotone f ∨ Antitone f)
    (h : ∀ q, 0 ≤ f q) (p : Fin P) {w : ℝ}
    (h₁ : w ≤ p.val + 1) (h₂ : w ≤ P - (p.val:ℝ)) :
    w * f p ≤ ∑ q, f q := by
  suffices ∃ s : Finset (Fin P), w ≤ s.card ∧ ∀ q ∈ s, f p ≤ f q by
    obtain ⟨s,hs,hf⟩ := this
    calc
      _ ≤ (s.card : ℝ) * f p := mul_le_mul_of_nonneg_right hs (h p)
      _ ≤ ∑ q ∈ s, f q := by simpa using Finset.sum_le_sum hf
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => h _)
  rcases hf with hf|hf
  · exact ⟨Finset.Ici p, by rwa [Fin.card_Ici, Nat.cast_sub p.isLt.le],
      fun q e => hf (Finset.mem_Ici.mp e)⟩
  · exact ⟨Finset.Iic p, by simpa [Fin.card_Iic] using h₁, fun q e => hf (Finset.mem_Iic.mp e)⟩

lemma middle_le {x : Fin P → X} (hx : Monotone x ∨ Antitone x) (y : X)
    (p : Fin P) {w : ℝ} (h₁ : w ≤ p.val + 1) (h₂ : w ≤ P - (p.val:ℝ)) :
    w * dist (x p) y ^ 2 ≤ ∑ q, dist (x q) y ^ 2 := by
  simp_rw [cost]
  rw [← integral_finsetSum _ (fun p _ => int _ _), ← integral_const_mul]
  refine integral_mono ((int _ _).const_mul _) (integrable_finsetSum _ fun p _ => int _ _)
    (fun s => ?_)
  simp only [both, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [mul_left_comm, mul_add w]
  refine mul_le_mul_of_nonneg_left
    (add_le_add
      (sum_majorant (f := fun q => call (x q) y s) ?_ (fun _ => call_nonneg ..) p h₁ h₂)
      (sum_majorant (f := fun q => call y (x q) s) ?_ (fun _ => call_nonneg ..) p h₁ h₂))
    (by norm_num)
  · exact hx.symm.imp (fun h _ _ e => call_anti_left (h e) y s)
      (fun h _ _ e => call_anti_left (h e) y s)
  · exact hx.imp (fun h _ _ e => call_mono_right y (h e) s)
      (fun h _ _ e => call_mono_right y (h e) s)

lemma half_le_twice_avg {x : Fin P → X} (hx : Monotone x ∨ Antitone x) (y : X)
    (p : Fin P) (hp : p.val = P/2) :
    dist (x p) y ^ 2 ≤ 2 * ((∑ q, dist (x q) y ^ 2)/P) := by
  rw [← mul_div_assoc, le_div_iff₀ (by exact_mod_cast p.pos)]
  have h₁ : (P : ℝ) ≤ p.val * 2 + 1 := by exact_mod_cast (by omega : P ≤ p.val * 2 + 1)
  have h₂ : (p.val : ℝ)*2 ≤ P := by exact_mod_cast (by omega : p.val * 2 ≤ P)
  linarith [middle_le hx y p (w := P/2) (by linarith) (by linarith)]

end OAI.NumberTheory.Transcendence.Schanuel.Window
