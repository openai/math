module

public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Worst rectangle deficit

Setup: an operation `w` taking cuts of a wire X to cuts on a wire Z
(e.g. right whiskering from X to XY), and a kernel K on Z.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge

open scoped Ac

variable {C : Ac} [Abel C] [Measured C] {X Y Z X' Z' : C}

lemma r_nonneg (U : Sb X) : 0 ≤ rk U := by
  simpa only [Sb.rk_bot] using rk_mono (bot_le : ⊥ ≤ U)

lemma r_le (U : Sb X) : rk U ≤ len C X := by
  simpa only [Sb.rk_top] using rk_mono (le_top : U ≤ ⊤)

variable (w : Sb X → Sb Z) (K : Sb Z) (s : ℝ)

/-- Least `d` such that every cut `U` has `s * rk U ≤ gap (w U) K + d`. -/
def deficit : ℝ := ⨆ U, (s * rk U - gap (w U) K)

private lemma aux (U : Sb X) :
    s * rk U - gap (w U) K ≤ |s| * len C X :=
  le_trans (sub_le_self _ (gap_nonneg _ _))
    (mul_le_mul (le_abs_self s) (r_le U) (r_nonneg U) (abs_nonneg s))

lemma le_deficit (U : Sb X) :
    s * rk U - gap (w U) K ≤ deficit w K s :=
  le_ciSup (f := fun U => s * rk U - gap (w U) K)
    ⟨_, Set.forall_mem_range.mpr (aux w K s)⟩ _

lemma deficit_le {d : ℝ} (h : ∀ U, s * rk U - gap (w U) K ≤ d) :
    deficit w K s ≤ d := ciSup_le h

lemma deficit_le_iff {w : Sb X → Sb Z} {K : Sb Z} {s d : ℝ} :
    deficit w K s ≤ d ↔ ∀ U, s * rk U ≤ gap (w U) K + d := by
  constructor
  · intro h U
    linarith [le_deficit w K s U]
  · intro h
    exact deficit_le _ _ _ fun U => by linarith [h U]

lemma deficit_nonneg (hw : w ⊥ = ⊥) : 0 ≤ deficit w K s := by
  simpa only [hw, gap_eq_zero.mpr (bot_le (a := K)), Sb.rk_bot,
    mul_zero, sub_zero] using le_deficit w K s ⊥

lemma deficit_bound : deficit w K s ≤ |s| * len C X :=
  deficit_le _ _ _ (aux w K s)

lemma deficit_le_change_K (L : Sb Z) :
    deficit w K s ≤ deficit w L s + gap K L := by
  apply deficit_le
  intro U
  linarith only [le_deficit w L s U, gap_triangle (w U) K L]

lemma deficit_le_change_s (t : ℝ) :
    deficit w K s ≤ deficit w K t + |s - t| * len C X := by
  apply deficit_le
  intro U
  have := mul_le_mul (le_abs_self (s - t)) (r_le U) (r_nonneg U) (abs_nonneg _)
  linarith only [this, le_deficit w K t U]

lemma split_rk (f : Mor X Y) (U : Sb X) :
    rk U = rk (f.push U) + rk (U ⊓ f.ker) :=
  ((len C).sb_push_add f U).symm

lemma rk_monic {f : Mor X Y} (hf : f.Monic) (U : Sb X) : rk (f.push U) = rk U := by
  simpa [hf.ker, Sb.rk_bot] using (split_rk f U).symm

/-- Transport: if `g` carries `K` into `K'`, and
`w'` on every image is contained in the corresponding image,
any loss is paid by the kernel on X. Only the containment direction needed. -/
lemma deficit_le_push {w : Sb X → Sb Z} {K : Sb Z} {w' : Sb X' → Sb Z'}
    {K' : Sb Z'} (f : Mor X X') (g : Mor Z Z')
    (hw : ∀ U, w' (f.push U) ≤ g.push (w U)) (hk : g.push K ≤ K') :
    deficit w K s ≤ deficit w' K' s + |s| * rk f.ker := by
  apply deficit_le
  intro U
  have h : gap (w' (f.push U)) K' ≤ gap (w U) K :=
    (gap_mono_left (hw U) _).trans ((gap_anti_right hk _).trans (g.gap_push _ _))
  rw [split_rk f U]
  have := mul_le_mul (le_abs_self s) (rk_mono (inf_le_right (a := U) (b := f.ker)))
    (r_nonneg _) (abs_nonneg _)
  linarith only [this, h, le_deficit w' K' s (f.push U)]
lemma deficit_le_monic {w : Sb X → Sb Z} {K : Sb Z} {w' : Sb X' → Sb Z'}
    {K' : Sb Z'} {f : Mor X X'} (hf : f.Monic) (g : Mor Z Z')
    (hw : ∀ U, w' (f.push U) ≤ g.push (w U)) (hk : g.push K ≤ K') :
    deficit w K s ≤ deficit w' K' s := by
  simpa [hf.ker, Sb.rk_bot] using deficit_le_push s f g hw hk

variable {X₁ X₂ Z₁ Z₂ : C}
  {w₁ : Sb X₁ → Sb Z₁} {w₂ : Sb X₂ → Sb Z₂} {K₁ : Sb Z₁} {K₂ : Sb Z₂}

/-- Short-sequence criterion for a cutwise rank identity. -/
lemma rk_extension {i : Mor X₁ X} {p : Mor X X₂} (hi : i.Monic)
    (h : i.range = p.ker) (U : Sb X) :
    rk (i.pull U) + rk (p.push U) = rk U := by
  rw [← rk_monic hi, Mor.push_pull, h, add_comm]
  exact (split_rk p U).symm

lemma gap_extension {i : Mor X₁ X} {p : Mor X X₂}
    (hi : i.Monic) (h : i.range = p.ker) (U V : Sb X) :
    gap (i.pull U) (i.pull V) + gap (p.push U) (p.push V) ≤ gap U V := by
  have ht : p.push (U ⊓ V) ≤ p.push U ⊓ p.push V :=
    le_inf (p.push_mono inf_le_left) (p.push_mono inf_le_right)
  unfold gap
  rw [← Mor.pull_inf]
  linarith only [rk_mono ht, rk_extension hi h U, rk_extension hi h (U ⊓ V)]

variable {w K} in
/-- Subadditivity in extensions. It suffices to check containment on each cut. -/
lemma deficit_le_extension
    {i : Mor X₁ X} {p : Mor X X₂} (hi : i.Monic) (h : i.range = p.ker)
    {j : Mor Z₁ Z} {q : Mor Z Z₂} (hj : j.Monic) (h' : j.range = q.ker)
    (h₁ : ∀ U, w₁ (i.pull U) ≤ j.pull (w U)) (h₂ : ∀ U, w₂ (p.push U) ≤ q.push (w U))
    (hK₁ : j.pull K ≤ K₁) (hK₂ : q.push K ≤ K₂) :
    deficit w K s ≤ deficit w₁ K₁ s + deficit w₂ K₂ s := by
  apply deficit_le
  intro U
  have hgap : gap (w₁ (i.pull U)) K₁ + gap (w₂ (p.push U)) K₂ ≤ gap (w U) K :=
    le_trans (add_le_add
      ((gap_mono_left (h₁ U) _).trans (gap_anti_right hK₁ _))
      ((gap_mono_left (h₂ U) _).trans (gap_anti_right hK₂ _))) (gap_extension hj h' _ _)
  rw [← rk_extension hi h U, mul_add]
  linarith only [hgap, le_deficit w₁ K₁ s (i.pull U), le_deficit w₂ K₂ s (p.push U)]

lemma gap_sup_le (U V K : Sb X) :
    gap (U ⊔ V) K ≤ gap U K + gap V K := by
  have := gap_sup_add_gap_inf U V K K
  rw [sup_idem, inf_idem] at this
  exact (le_add_of_nonneg_right (gap_nonneg _ _)).trans this

lemma rk_sup_disjoint {U V : Sb X} (h : U ⊓ V = ⊥) :
    rk (U ⊔ V) = rk U + rk V := by
  simpa only [h, Sb.rk_bot, add_zero] using Ranked.rk_sup_add_rk_inf U V

variable {w K} in
/-- Joint realization lower bound. -/
lemma deficit_le_joint
    {i₁ : Mor X₁ X} {i₂ : Mor X₂ X} (hi₁ : i₁.Monic) (hi₂ : i₂.Monic)
    (hd : i₁.range ⊓ i₂.range = ⊥)
    (j₁ : Mor Z₁ Z) (j₂ : Mor Z₂ Z)
    (hsup : ∀ U V, w (U ⊔ V) = w U ⊔ w V)
    (h₁ : ∀ U, w (i₁.push U) ≤ j₁.push (w₁ U)) (h₂ : ∀ U, w (i₂.push U) ≤ j₂.push (w₂ U))
    (hK₁ : j₁.push K₁ ≤ K) (hK₂ : j₂.push K₂ ≤ K) :
    deficit w₁ K₁ s + deficit w₂ K₂ s ≤ deficit w K s := by
  rw [← le_sub_iff_add_le]
  apply deficit_le
  intro U₁
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
  apply deficit_le
  intro U₂
  rw [le_sub_iff_add_le']
  have hdst : i₁.push U₁ ⊓ i₂.push U₂ = ⊥ :=
    bot_unique ((inf_le_inf (i₁.push_le_range _) (i₂.push_le_range _)).trans_eq hd)

  refine le_trans ?_ (le_deficit w K s (i₁.push U₁ ⊔ i₂.push U₂))
  rw [rk_sup_disjoint hdst, rk_monic hi₁, rk_monic hi₂, mul_add, hsup]
  rw [sub_add_sub_comm, sub_le_sub_iff_left]
  refine (gap_sup_le ..).trans (add_le_add ?_ ?_)
  · exact (gap_mono_left (h₁ U₁) _).trans ((gap_anti_right hK₁ _).trans (j₁.gap_push _ _))
  · exact (gap_mono_left (h₂ U₂) _).trans ((gap_anti_right hK₂ _).trans (j₂.gap_push _ _))

/-- Numeric padding step: nonnegative additive deficit, invariant under
replacing a padding with one of the same rank. -/
lemma padding_le {α : Type*} (r d : α → ℝ)
    (hr : ∀ a, 0 ≤ r a) (hd : ∀ a, 0 ≤ d a)
    (h : ∀ a b, r a = r b → d a ≤ d b)
    (ha : ∀ a b, ∃ c, r c = r a + r b ∧ d c = d a + d b)
    (he : ∀ x : ℝ, 0 ≤ x → ∃ a, r a = x)
    {u : α} (hu : r u = 1) (a : α) :
    d a ≤ d u * r a := by
  have hm x y (hxy : r x ≤ r y) : d x ≤ d y := by
    obtain ⟨z, hz⟩ := he _ (sub_nonneg.mpr hxy)
    obtain ⟨w, hw, hw'⟩ := ha x z
    have := h w y (by rw [hw, hz, add_sub_cancel])
    linarith only [this, hw', hd z]
  specialize hd u
  have hk x (n : ℕ) : ∃ y, r y = n * r x ∧ d y = n * d x := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul]
      obtain ⟨z, hz⟩ := he 0 le_rfl
      obtain ⟨w, hw, hw'⟩ := ha z z
      have h' : r w = r z := by rw [hw, hz, add_zero]
      exact ⟨z, hz, by linarith only [hw', h w z h', h z w h'.symm]⟩
    | succ n ih =>
      obtain ⟨y, h₁, h₂⟩ := ih
      simpa only [Nat.cast_succ, add_mul, one_mul, ← h₁, ← h₂] using ha y x
  by_contra! hlo
  obtain ⟨n, hn⟩ := Archimedean.arch (d u + 1) (sub_pos.mpr hlo)
  rw [nsmul_eq_mul] at hn
  obtain ⟨x, hrx, hdx⟩ := hk a n
  obtain ⟨y, hry, hdy⟩ := hk u ⌈r x⌉₊
  apply lt_irrefl (d u + 1)
  calc
    d u + 1 ≤ (n : ℝ) * (d a - d u * r a) := hn
    _ = d x - r x * d u := by rw [hdx, hrx]; ring
    _ ≤ d y - r x * d u :=
      sub_le_sub_right (hm x y (by rw [hry, hu, mul_one]; exact Nat.le_ceil _)) _
    _ ≤ d u := by
      rw [hdy]
      linarith only [mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (hr x)).le hd]
    _ < d u + 1 := by simp

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
