module

public import OAI.NumberTheory.ShaFiniteness.Direct.Spec

/-!
# Containment from masks

Coefficient-wise support implies inclusions for a representation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA Op Stage Obj OAI.NumberTheory.HeckeWeil.AR

variable {S : NSA.Obj.{0}} [HIdx S] {K G : Type} [Field K] [Group G]
    {p q : IPred S} {f : Op S K G}

lemma Op.mask_mul_eq_of_coeff (h : ∀ x y g, f.coeff x y g ≠ 0 → y ∈ p → x ∈ q) :
    mask q * (f * mask p) = f * mask p := by
  apply ext; intro x y g
  rw [coeff_mask_mul, coeff_mul_mask]
  split
  · rfl
  rename_i hx
  split
  · rename_i hy
    exact (not_imp_comm.mp (fun hn => h x y g hn hy) hx).symm
  rfl

variable {n : ℕˢ} [Fits S n] [NumberField K] {C : Stage} {V : C.Obj}
    {act : Op S K G → (V ⟶ₒ V)} (h : SpecAction n act)

include h

namespace SpecAction

omit [Fits S n] in
lemma mask_le (hp : ∀ x, x ∈ p → x ∈ q) :
    (act (mask p)).range ≤ (act (mask q)).range := by
  have e : mask p = mask q * (mask p : Op S K G) := by
    rw [mask_mul]
    congr 1
    standardize with hp
    exact funext fun _ => (propext (and_iff_right_of_imp (hp _))).symm
  rw [e, h.mul (rat_mask _) (rat_mask _), ← Hom.map_top, Hom.mul_map]
  exact Hom.map_le_range ..

lemma map_mask (hf : f.Rat n)
    (hp : ∀ x y g, f.coeff x y g ≠ 0 → y ∈ p → x ∈ q) :
    (act f).map (act (mask p)).range ≤ (act (mask q)).range := by
  rw [← Hom.map_top, ← Hom.mul_map, ← h.mul hf (rat_mask _),
    ← mask_mul_eq_of_coeff hp, h.mul (rat_mask _) (hf.mul (rat_mask _)), Hom.mul_map]
  exact Hom.map_le_range ..

variable [C.Full] {ι κ : Type} [Fintype ι] [Fintype κ]
    {b : S ⟶ᵢ fixed ι} {b' : S ⟶ᵢ fixed κ} {s : Set ι} {s' : Set κ}

lemma blocks_mask_le (hp : ∀ x : S, ★(b x ∈ s) → ★(b' x ∈ s')) :
    (h.blocks b).mask s ≤ (h.blocks b').mask s' := by
  rw [blocks_mask, blocks_mask]
  apply h.mask_le
  standardize with hp
  exact hp

lemma map_blocks_mask (hf : f.Rat n)
    (hp : ∀ x y g, f.coeff x y g ≠ 0 → ★(b y ∈ s) → ★(b' x ∈ s')) :
    (act f).map ((h.blocks b).mask s) ≤ (h.blocks b').mask s' := by
  rw [blocks_mask, blocks_mask]
  apply h.map_mask hf
  standardize with hp
  exact hp

variable [FlagTheory.{1}] {a : ι → ℝ} {a' : κ → ℝ}

lemma flag_le_shift {c : ℝ} (hp : ∀ x : S, ★(a (b x) ≤ a' (b' x) + c)) :
    (h.blocks b).flag a ≤ shift ((h.blocks b').flag a') c := by
  apply le_iff_cut.mpr
  intro r
  rw [cut_shift, Blocks.cut_flag, Blocks.cut_flag]
  apply h.blocks_mask_le
  standardize with hp
  intro x hx
  exact sub_le_iff_le_add.mpr (le_trans hx (hp x))

lemma stable_flag (hf : f.Rat n)
    (hp : ∀ x y g, f.coeff x y g ≠ 0 → ★(a (b y) ≤ a (b x))) (r : ℝ) :
    (act f).Stable (cut ((h.blocks b).flag a) r) := by
  rw [Blocks.cut_flag]
  apply h.map_blocks_mask hf
  standardize with hp
  exact fun x y g he hy => le_trans hy (hp x y g he)

end SpecAction

omit h

lemma dist_le_of_shift {X : Type*} [Flags X] {x y : X} {c : ℝ} (hc : 0 ≤ c)
    (hx : x ≤ shift y c) (hy : y ≤ shift x c) :
    dist x y ≤ √(rate X) * c := by
  have : x ⊔ y ≤ shift (x ⊓ y) c := by
    rw [shift_inf]
    exact sup_le (le_inf (le_shift _ hc) hx) (le_inf hy (le_shift _ hc))
  rw [← dist_inf_sup]
  refine (dist_mono_left (inf_le_left.trans le_sup_left) this).trans_eq ?_
  rw [dist_comm, dist_to_shift, abs_of_nonneg hc]

end OAI.NumberTheory.ShaFiniteness
