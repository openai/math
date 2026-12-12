module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Firm
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Auxiliary univariate lemmas for preparing roots
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Rect

open Set Filter Topology


open Polynomial

/-- Changing primitive element doesn't increase an equation degree.
We only need some nonzero polynomial equation, not a monic one.
Use the obvious linear system, with enough slack. -/
lemma dvd_comp_small {R : Type*} [CommRing R] [IsDomain R] {p : R[X]}
    (hp : p ≠ 0) (q : R[X]) :
    ∃ a : R[X], a ≠ 0 ∧ a.natDegree ≤ p.natDegree ∧ p ∣ a.comp q := by
  let d := p.natDegree
  let D := d * q.natDegree
  let V := fun n => degreeLT R (n+1)
  let L : (V d × V D) →ₗ[R] R[X] :=
    { toFun := fun (a, b) => a.val.comp q - p*b.val
      map_add' := by
        rintro ⟨a, b⟩ ⟨a', b'⟩
        simp [add_comp]
        ring
      map_smul' := by
        rintro r ⟨a, b⟩
        simp [smul_comp, smul_sub] }
  have mem (n) (a : R[X]) : a ∈ V n ↔ a.natDegree ≤ n := by
    rw [show V n = degreeLE R n from degreeLT_succ_eq_degreeLE, mem_degreeLE]
    exact natDegree_le_iff_degree_le.symm
  let L' := L.codRestrict (V (d+D)) (by
    rintro ⟨a, b⟩
    rw [mem]
    apply (natDegree_sub_le _ _).trans
    refine max_le ?_ ?_
    · rw [natDegree_comp]
      exact (Nat.mul_le_mul_right _ ((mem _ _).mp a.property)).trans (Nat.le_add_left D d)
    · exact natDegree_mul_le.trans (Nat.add_le_add_left ((mem _ _).mp b.property) d))
  have hk : L'.ker ≠ ⊥ := by
    intro he
    let e (n) : V n ≃ₗ[R] (Fin (n+1) → R) := degreeLTEquiv _ _
    let i : (Fin ((d+1) + (D+1)) → R) ≃ₗ[R] (V d × V D) :=
      (LinearEquiv.piCongrLeft R (fun _ => R)
        (@finSumFinEquiv (d+1) (D+1)).symm).trans <|
      (LinearEquiv.sumArrowLequivProdArrow _ _ R R).trans
        ((e d).symm.prodCongr (e D).symm)
    have := StrongRankCondition.le_of_fin_injective
      ((e _).toLinearMap.comp (L'.comp i.toLinearMap))
      (by exact (e _).injective.comp ((LinearMap.ker_eq_bot.mp he).comp i.injective))
    omega
  obtain ⟨⟨a, b⟩, hab, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have he : a.val.comp q = p * b.val :=
    sub_eq_zero.mp (congrArg Subtype.val (LinearMap.mem_ker.mp hab))
  refine ⟨_, fun h => hn ?_, (mem _ _).mp a.property, _, he⟩
  rw [h, zero_comp] at he
  exact Prod.ext (Subtype.ext h) (Subtype.ext ((mul_eq_zero.mp he.symm).resolve_left hp))

/-! ## Dominant balance at a nonzero root -/

private lemma two_terms {ι : Type*} [Fintype ι] [LinearOrder ι] (f : ι → ℝ)
    (h : ∑ i, f i = 0) (hne : ∃ i, f i ≠ 0) :
    let d : ℝ := Fintype.card ι
    ∃ i j, i < j ∧ 0 < |f i| ∧ 0 < |f j| ∧ |f i| ≤ d * |f j| ∧ |f j| ≤ d * |f i| := by
  intro d
  obtain ⟨k, hk⟩ := hne
  have : Nonempty ι := ⟨k⟩
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun i => |f i|) Finset.univ_nonempty
  have hi0 := (abs_pos.mpr hk).trans_le (hi k (Finset.mem_univ _))
  let s := Finset.univ.erase i
  have hs : |f i| ≤ ∑ j ∈ s, |f j| := by
    apply le_trans _ (Finset.abs_sum_le_sum_abs _ _)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
    rw [eq_neg_of_add_eq_zero_left h, abs_neg]
  have hsne : s.Nonempty := by
    by_contra! hn
    rw [hn, Finset.sum_empty] at hs
    exact hi0.not_ge hs
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun j => |f j|) hsne
  have hd : 1 ≤ d := by dsimp [d]; exact_mod_cast Fintype.card_pos (α:=ι)
  have hij : |f i| ≤ d * |f j| := by
    apply hs.trans
    calc
      _ ≤ ∑ _k ∈ s, |f j| := Finset.sum_le_sum hmax
      _ = (s.card:ℝ)*|f j| := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [d]; exact_mod_cast s.card_le_univ) (abs_nonneg _)
  have hj0 : 0 < |f j| := pos_of_mul_pos_right (hi0.trans_le hij) (zero_le_one.trans hd)
  have hji : |f j| ≤ d * |f i| :=
    (hi j (Finset.mem_univ _)).trans (le_mul_of_one_le_left hi0.le hd)
  rcases (Finset.mem_erase.mp hj).1.lt_or_gt with hlt|hlt
  · exact ⟨j, i, hlt, hj0, hi0, hji, hij⟩
  · exact ⟨i, j, hlt, hi0, hj0, hij, hji⟩

lemma root_scale {p : ℝ[X]} {y : ℝ} {d : ℕ} (hp : p ≠ 0)
    (hd : p.natDegree ≤ d) (hy : y ≠ 0) (he : p.eval y = 0) :
    ∃ i j : Fin (d+1), i < j ∧
      |y| / (rad (j.val-i.val) (p.coeff i) / rad (j.val-i.val) (p.coeff j)) ∈
        Icc (d+1:ℝ)⁻¹ (d+1:ℝ) := by
  let f := fun i : Fin (d+1) => p.coeff i * y^i.val
  have hf : ∑ i, f i = 0 := by
    rw [← packed_eq hd] at he
    simpa [packed, eval_finsetSum] using he
  have hn : ∃ i, f i ≠ 0 :=
    ⟨⟨_, Nat.lt_succ_of_le hd⟩, mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (pow_ne_zero _ hy)⟩
  obtain ⟨i, j, hlt, hi, hj, hij, hji⟩ := two_terms f hf hn
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hij hji
  refine ⟨i, j, hlt, ?_⟩
  let k := j.val-i.val
  have hk : k ≠ 0 := (Nat.sub_pos_of_lt hlt).ne'
  let z := |y| / (rad k (p.coeff i) / rad k (p.coeff j))
  have hz : 0 ≤ z := div_nonneg (abs_nonneg _) (div_nonneg (rad_nonneg ..) (rad_nonneg ..))
  have hpow : z^k = |f j| / |f i| := by
    dsimp [z, f]
    rw [div_pow, div_pow, rad_pow hk, rad_pow hk, abs_mul, abs_mul, abs_pow, abs_pow]
    have hyj : |y|^j.val = |y|^k * |y|^i.val := by rw [← pow_add, Nat.sub_add_cancel hlt.le]
    rw [hyj, mul_left_comm, div_div_eq_mul_div]
    rw [← mul_assoc, mul_div_mul_right _ _ (pow_ne_zero _ (abs_ne_zero.mpr hy))]
  have hb : (d+1:ℝ) ≤ (d+1:ℝ)^k := by
    simpa using pow_le_pow_right₀ (show 1 ≤ (d+1:ℝ) by simp) (show 1 ≤ k by omega)
  change z ∈ _
  constructor
  · apply (pow_le_pow_iff_left₀ (by positivity) hz hk).mp
    rw [inv_pow, hpow]
    apply (inv_anti₀ (by positivity) hb).trans
    rw [← one_div, div_le_div_iff₀ (by positivity) hi, one_mul, mul_comm]
    exact hij
  · apply (pow_le_pow_iff_left₀ hz (by positivity) hk).mp
    rw [hpow]
    exact ((div_le_iff₀ hi).mpr hji).trans hb

/-! ## Choosing the center for padding -/

/-- An isolated root (no marks for the zero polynomial). -/
def Mark (p : ℝ[X]) (t : ℝ) : Prop := p ≠ 0 ∧ p.eval t = 0

lemma marks (p : ℝ[X]) : {x | Mark p x} = ↑p.roots.toFinset := by
  ext
  simp [Mark, mem_roots', IsRoot]

lemma finite_mark (p : ℝ[X]) : {x | Mark p x}.Finite :=
  marks p ▸ Finset.finite_toSet _

lemma card_mark (p : ℝ[X]) : {x | Mark p x}.ncard ≤ p.natDegree := by
  rw [marks, Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans (card_roots' _)

/-- Critical marks: always including the zero center. -/
def Critical (p : ℝ[X]) (t : ℝ) : Prop :=
  t = 0 ∨ Mark (derivative p) t ∨ Mark (derivative (derivative p)) t

def Center (p : ℝ[X]) (z c : ℝ) : Prop :=
  Critical p c ∧ ∀ y, Critical p y →
    |z-c| ≤ |z-y| ∧ (|z-c| = |z-y| → c ≤ y)

lemma center_unique (p : ℝ[X]) (z : ℝ) : ∃! c, Center p z c := by
  have hf : {t | Critical p t}.Finite :=
    ((finite_mark _).union (finite_mark _)).insert _
  obtain ⟨a, ha, h⟩ := exists_min_image _ (fun t => |z-t|) hf ⟨0, .inl rfl⟩
  obtain ⟨c, ⟨hc, he⟩, hmin⟩ := exists_min_image
    {t | Critical p t ∧ |z-t| = |z-a|} id (hf.subset fun _ hx => hx.1) ⟨_, ha, rfl⟩
  have hc' : Center p z c :=
    ⟨hc, fun y hy => ⟨he.trans_le (h y hy), fun h' => hmin y ⟨hy, h'.symm.trans he⟩⟩⟩
  refine ⟨c, hc', fun y (hy : Center p z y) => ?_⟩
  have hyc := hy.2 c hc'.1
  have hcy := hc'.2 y hy.1
  have e := hyc.1.antisymm hcy.1
  exact (hyc.2 e).antisymm (hcy.2 e.symm)

def center (p : ℝ[X]) (z : ℝ) : ℝ := (center_unique p z).exists.choose

lemma center_spec (p : ℝ[X]) (z : ℝ) : Center p z (center p z) :=
  (center_unique p z).exists.choose_spec

lemma center_eq {p : ℝ[X]} {z c : ℝ} : center p z = c ↔ Center p z c :=
  ⟨fun e => e ▸ center_spec _ _, (center_unique _ _).unique (center_spec _ _)⟩

lemma Center.bound {p : ℝ[X]} {z c : ℝ} (h : Center p z c) :
    |z-c| ≤ |z| := by simpa using (h.2 0 (.inl rfl)).1

lemma Center.secure {p : ℝ[X]} {z c s : ℝ} (h : Center p z c)
    (hz : p.eval z = 0) (hs : 0 < (z-c)/s) :
    Secure (shift p c s) ((z-c)/s) := by
  apply secure_shift _ hz hs
  · intro y hy he
    by_contra hn
    exact hy.not_ge (h.2 y (.inr (.inl ⟨hn, he⟩))).1
  · intro y hy he
    by_contra hn
    exact hy.not_ge (h.2 y (.inr (.inr ⟨hn, he⟩))).1
  · rintro rfl; simp at hs

end OAI.NumberTheory.Transcendence.Rect
