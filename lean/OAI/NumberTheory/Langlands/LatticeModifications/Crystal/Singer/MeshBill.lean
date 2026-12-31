module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Tune
import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Queue
import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Prices
import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Fits

/-!
# Mesh telescoping of price bills

Spend at most all the cell bills to cover the full volume; on a finite box add negligible
expense for its far boundary.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer

open scoped Classical
open Filter

variable {S : Type} [Fintype S] {n : ℕ} {δ : ℝ}

private def score (δ : ℝ) (a : S → Fin n) (k : S) : ℝ := (a k).val * δ

/-- Boundary blockers. -/
private def blockers (S : Type) [Fintype S] (n : ℕ) (δ : ℝ) : Finset (S → ℝ) :=
  Finset.univ.image (fun t : (S → Fin n) × S ↦
    Function.update (score δ t.1) t.2 (n * δ))

private def Q (δ : ℝ) (P : Finset (S → Fin n)) :=
  P.image (score δ) ∪ blockers S n δ

private lemma Q_pos (hδ : 0 < δ) (P : Finset (S → Fin n)) :
    ∀ s ∈ Q δ P, 0 ≤ s := by
  simp only [Q, blockers, Finset.mem_union, Finset.mem_image]
  rintro _ (⟨_,_,rfl⟩|⟨_,_,rfl⟩) k
  · exact mul_nonneg (Nat.cast_nonneg _) hδ.le
  · rw [Function.update_apply]
    split <;> exact mul_nonneg (Nat.cast_nonneg _) hδ.le

private def index (a : S → Fin n) : ℝ := -(∑ k, ((a k).val : ℝ))

private lemma neighbors (δ : ℝ) (a : S → Fin n) (k : S) :
    Function.update (score δ a) k (score δ a k + δ) ∈ Q δ (pred index a) := by
  have hv : score δ a k + δ = ((a k).val + 1 : ℕ) * δ := by
    simp [score, add_mul]
  rw [hv]
  obtain h|h := (show (a k).val + 1 ≤ n from (a k).isLt).eq_or_lt
  · apply Finset.mem_union_right
    rw [h]
    exact Finset.mem_image.mpr ⟨(a,k), Finset.mem_univ _, rfl⟩
  apply Finset.mem_union_left
  let b := Function.update a k (⟨(a k).val + 1,h⟩ : Fin n)
  refine Finset.mem_image.mpr ⟨b, mem_pred_of_lt ?_,?_⟩
  · apply neg_lt_neg
    refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨k, Finset.mem_univ _, by simp [b]⟩
    by_cases hj : j = k <;> simp [b,hj]
  · ext j; by_cases hj : j = k <;> simp [score,b,hj]

private lemma q_raise (t : Tune S) (δ : ℝ) (a : S → Fin n) (P) :
    t.price (Q δ (insert a P)) - t.price (Q δ P) =
      t.raise (Q δ P) (score δ a) := by
  simp [Q, Tune.raise]

private lemma q_total (t : Tune S) (δ : ℝ) (hn : 0 < n) :
    t.volume ≤ t.price (Q (n:=n) δ Finset.univ) :=
  t.mono (Finset.singleton_subset_iff.mpr (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨fun _ ↦ ⟨0,hn⟩, Finset.mem_univ _, by ext; simp [score]⟩)))

private lemma q_init (n : ℕ) {t : Tune S} (ht : t.fully) (hδ : 0 < δ) :
    t.price (Q (n:=n) δ ∅) ≤
      Fintype.card S * (t.volume * Real.exp (-(n * δ))) := by
  let x (k j : S) := if k = j then n * δ else 0
  have eq (k : S) : t.price {x k} = t.volume * Real.exp (-(n * δ)) := by
    have hx : 0 ≤ x k := by intro; dsimp [x]; split <;> positivity
    rw [ht _ hx, decay]
    congr 1
    simp [x, apply_ite (fun a ↦ Real.exp (-a))]
  refine (t.cover_family x ?_).trans (by simp [eq])
  intro s hs
  simp only [Q, Finset.image_empty, Finset.empty_union, blockers, Finset.mem_image] at hs
  obtain ⟨⟨a,k⟩,_,rfl⟩ := hs
  refine ⟨k, fun j ↦ ?_⟩
  by_cases hj : j = k
  · simp [x,hj]
  simpa [x,hj,Ne.symm hj] using
    (show 0 ≤ score δ a j from mul_nonneg (Nat.cast_nonneg _) hδ.le)

private lemma decay_sum (S : Type) [Fintype S] (n : ℕ) (hδ : 0 < δ) :
    ∑ a : S → Fin n, decay (score δ a) ≤ (1 - Real.exp (-δ))⁻¹ ^ Fintype.card S := by
  let r := Real.exp (-δ)
  have hr : 0 < r := Real.exp_pos _
  have hr1 : 0 < 1 - r := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ))
  have hs : ∑ i : Fin n, r ^ i.val ≤ (1-r)⁻¹ := by
    rw [Fin.sum_univ_eq_sum_range (r ^ ·), ← one_div, le_div_iff₀ hr1, geom_sum_mul_neg]
    exact sub_le_self _ (by positivity)
  simp only [decay, score, ← mul_neg, Real.exp_nat_mul]
  rw [← Fintype.prod_sum (fun (_ : S) (i : Fin n) ↦ r ^ i.val), Finset.prod_const,
    Finset.card_univ]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hr.le _) hs _

variable {I : Type*} {L : I → Type} [∀ i, Fintype (L i)]
  {U : UFrame I} {d : ℕ} {p : (i : I) → L i → S → Pitch} {t : Tune S}

public theorem Tremolo.mesh_bill (ht : Tremolo U d t p) (hδ : 0 < δ)
    (G : Finset ℝ) (hG : G.Nonempty) (hg : ∀ g ∈ G, 0 < g) :
    Fits U (fun _ ↦ t.volume)
      (fun i ↦ (1 - Real.exp (-δ))⁻¹ ^ Fintype.card S * bill d p δ G hG i) := by
  let c (n : ℕ) := Fintype.card S * (t.volume * Real.exp (-(n * δ)))
  have hc : Tendsto c atTop (nhds 0) := by
    have hf : Tendsto (fun n : ℕ ↦ (n:ℝ)*δ) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hδ
    simpa [c, Function.comp_def] using
      ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hf).const_mul t.volume).const_mul
        (Fintype.card S : ℝ)
  apply Fits.limit_const hc
  filter_upwards [eventually_gt_atTop 0] with n hn
  let f (P : Finset (S → Fin n)) := t.price (Q δ P)
  have row (a : S → Fin n) :
      Fits U (fun _ ↦ f (insert a (pred index a)) - f (pred index a))
        (fun i ↦ decay (score δ a) * bill d p δ G hG i) := by
    simp only [f, q_raise]
    exact ht.billed hδ G hG hg (Q_pos hδ _) (fun _ ↦ mul_nonneg
      (Nat.cast_nonneg _) hδ.le) (neighbors δ a)
  have h := Fits.sum Finset.univ (fun a _ ↦ row a)
  simp only [sum_tel index (initial_univ _) f, ← Finset.sum_mul] at h
  apply (h.add (Fits.refl U (fun _ ↦ c n))).mono
  · intro _
    exact sub_le_iff_le_add.mp (sub_le_sub (q_total t δ hn) (q_init n ht.volume hδ))
  · exact fun i ↦ add_le_add
      (mul_le_mul_of_nonneg_right (decay_sum _ _ hδ) (bill_nonneg p hδ hg i)) le_rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer
