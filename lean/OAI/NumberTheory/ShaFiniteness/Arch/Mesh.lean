module

public import OAI.NumberTheory.ShaFiniteness.Arch.Holes
public import OAI.NumberTheory.ShaFiniteness.Op.Block

/-!
# Localization in paint

Off-mesh remainder has low rank after removing tiny entries.
Versions used on formal coefficient blocks allow row and column
masks and also scaling down.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits NSA NumberField

namespace OAI.NumberTheory.ShaFiniteness.Arch.Paint

variable {D : Script} {M N : Paint D} {w ε : ℝ}

/-- Off-mesh remainder criterion. -/
def Dust (M : Paint D) (w ε : ℝ) : Prop :=
  ∃ A : Paint D, Thin A ε ∧ Rate (M-A) (-w)

lemma Thin.mul_left (t : Thin M ε) (A : Paint D) : Thin (A*M) ε := by
  intro v
  refine le_trans ?_ (t v)
  rw [Pi.mul_apply]
  exact_mod_cast show rk _ ≤ rk _ from by standardize; exact Matrix.rank_mul_le_right ..

lemma Thin.mul_right (t : Thin M ε) (A : Paint D) : Thin (M*A) ε := by
  intro v
  refine le_trans ?_ (t v)
  rw [Pi.mul_apply]
  exact_mod_cast show rk _ ≤ rk _ from by standardize; exact Matrix.rank_mul_le_left ..

lemma Dust.mul_left (d : Dust M w ε) (r : Rate N 0) : Dust (N*M) w ε := by
  obtain ⟨A,t,e⟩ := d
  exact ⟨_, t.mul_left N, by simpa [mul_sub] using r.mul e⟩

lemma Dust.mul_right (d : Dust M w ε) (r : Rate N 0) : Dust (M*N) w ε := by
  obtain ⟨A,t,e⟩ := d
  exact ⟨_, t.mul_right N, by simpa [sub_mul] using e.mul r⟩


open Classical

variable {ι : Type} {S : Obj.{0}}

@[internal] def blocked (b : S ⟶ᵢ fixed ι) (r : ι → ι → Prop)
    (m : HMatrix S S ℂ) : HMatrix S S ℂ :=
  ★(Matrix.of fun i j => if r (b i) (b j) then 0 else m i j)

lemma Lip.blocked {m : HMatrix S S ℂ} {x : ℝˢ} (h : Lip m x)
    (b : S ⟶ᵢ fixed ι) (r : ι → ι → Prop) : Lip (Paint.blocked b r m) x := by
  standardize with h
  intro i j
  simp only [Matrix.of_apply]
  split
  · simp [Real.exp_nonneg]
  · exact h ..

variable (b : D.S ⟶ᵢ fixed ι) (r : InfinitePlace D.K → ι → ι → Prop)

def off (M : Paint D) : Paint D := fun v => blocked b (r v) (M v)

lemma Rate.off {c : ℝ} (h : Rate M c) : Rate (Paint.off b r M) c := by
  intro v
  obtain ⟨x,hx,e⟩ := h v
  exact ⟨x,hx.blocked ..,e⟩

/-- Localizes along `r`. -/
def Sharp (M : Paint D) (w ε : ℝ) : Prop :=
  Dust (off b r M) w ε


variable {b r}

lemma Sharp.mask_left (h : Sharp b r M w ε) (p : IPred D.S) :
    Sharp b r (wet D (Op.mask p) * M) w ε := by
  unfold Sharp
  convert Dust.mul_left h (rate_mask D p) using 1
  funext v
  unfold off
  rw [Pi.mul_apply, Pi.mul_apply, ← veil_eq]
  standardize
  ext i j
  simp

lemma Sharp.mask_right (h : Sharp b r M w ε) (p : IPred D.S) :
    Sharp b r (M * wet D (Op.mask p)) w ε := by
  unfold Sharp
  convert Dust.mul_right h (rate_mask D p) using 1
  funext v
  unfold off
  rw [Pi.mul_apply, Pi.mul_apply, ← veil_eq]
  standardize
  ext i j
  simp
  split_ifs <;> rfl

lemma Sharp.shrink (h : Sharp b r M w ε) (q : Nat.Primes) {a : ℝ} (ha : 0 ≤ a) :
    Sharp b r (wet D (D.pow q (-a)) * M) w ε := by
  unfold Sharp
  convert Dust.mul_left h ((rate_pow D q (-a)).mono (neg_nonpos.mpr ha)) using 1
  unfold Script.pow Op.qpow
  funext v
  unfold off
  rw [Pi.mul_apply, Pi.mul_apply]
  unfold wet
  standardize
  ext i j
  simp


/-- A bad label pair cannot transmit through the on-mesh piece. -/
lemma hit_off {v : InfinitePlace D.K} {i j : ι} (h : ¬ r v i j) (M : Paint D) :
    (wet D (Op.block b i) * (M - off b r M) * wet D (Op.block b j)) v = 0 := by
  rw [Pi.mul_apply, Pi.mul_apply, Pi.sub_apply, Op.block, Op.block, ← veil_eq, ← veil_eq]
  unfold off
  standardize
  ext x y
  simp
  rintro rfl rfl
  simp [h]

end OAI.NumberTheory.ShaFiniteness.Arch.Paint
