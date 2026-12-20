module
public import OAI.NumberTheory.RankCircuits.EC.Torus
public import OAI.NumberTheory.HeckeWeil.Money

/-!
## Padded partitions on the standard torus

Apart from a small fraction of the sample points, points close to a sample
point have the same label as it. Use balls at a grid of centers and one of
finitely many choices of common radius.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits.EC Classical Finset

lemma grid_cover (d : ℕ) [NeZero d] (P : Pt) :
    ∃ t : Grid d, dist P t.val ≤ (1/2:ℝ)/d := by
  let a := Z.frac d (d • P).up
  have ha : d • a = (d • P).up := Z.nsmul_frac ..
  have ht : d • (P - pr a) = 0 := by rw [smul_sub, ← map_nsmul, ha, pr_up, sub_self]
  refine ⟨⟨_, ht⟩, ?_⟩
  change dist P (P-pr a) ≤ _
  rw [dist_eq_norm, sub_sub_cancel]
  apply (norm_pr_le a).trans
  rw [le_div_iff₀ (by exact_mod_cast NeZero.pos d), mul_comm, ← Real.norm_natCast,
    ← norm_smul, Nat.cast_smul_eq_nsmul, ha, Pt.norm_up]
  exact Pt.norm_le _

variable {ι : Type*} [Fintype ι] {ε R : ℝ}

/-- A finer net. -/
lemma grid_net (hR : 0 < R) (hR' : R ≤ 1) :
    ∃ (d : ℕ) (_ : NeZero d) (f : Pt → Grid d),
      (∀ P, dist P (f P).val ≤ R) ∧ (Fintype.card (Grid d) : ℝ) ≤ 4 / R ^ 2 := by
  let d := ⌈1/R⌉₊
  let : NeZero d := ⟨by money⟩
  choose f hf using grid_cover d
  exact ⟨d, inferInstance, f, fun P => (hf P).trans (by money), by rw [Grid.card]; money⟩

/-- Select a relation with small exceptional set by double counting. -/
private lemma by_rows {m : ℕ} [NeZero m] (p : ι → Fin m → Prop)
    (h : ∀ i, #{j | p i j} ≤ 64) :
    ∃ j, #{i | p i j} * m ≤ Fintype.card ι * 64 := by
  by_contra! h'
  have : (∑ _j : Fin m, Fintype.card ι * 64) <
      (∑ j, #{i | p i j} * m) := sum_lt_sum_of_nonempty univ_nonempty (fun _ _ => h' _)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← sum_mul] at this
  rw [mul_comm, mul_lt_mul_iff_left₀ (NeZero.pos m)] at this
  simp only [card_filter] at this
  rw [sum_comm] at this
  exact not_le.mpr this (by
    simpa only [card_filter, sum_const, card_univ, smul_eq_mul]
      using sum_le_sum (s := univ) (fun i _ => h i))

private def flagged (n : ℕ) (P : Pt) (r b : ℝ) :=
  ∃ t : Grid (8*n), |dist P t.val - r| ≤ b

private lemma few {n m : ℕ} [NeZero n]
    (P : Pt) (r : Fin m → ℝ) (b : ℝ)
    (hr : ∀ j, r j + b ≤ 1 / (4*n))
    (hg : ∀ i j, |r i - r j| ≤ 2*b → i = j) :
    #{j | flagged n P (r j) b} ≤ 64 := by
  let s : Finset (Fin m) := {j | flagged n P (r j) b}
  have (j : s) := (mem_filter.mp j.property).2
  unfold flagged at this
  choose t ht using this
  let f (j : s) : Grid 8 := ⟨n • (t j).val,
    mem_grid.mpr (by rw [← mul_smul]; exact (t j).val_killed)⟩
  have hf : Function.Injective f := by
    intro i j h
    have hd : (t i).val - (t j).val ∈ grid n :=
      mem_grid.mpr (by rw [smul_sub, sub_eq_zero]; exact congrArg Subtype.val h)
    rcases eq_or_ne (t i).val (t j).val with he|hne
    · have hi := ht i
      rw [he] at hi
      exact Subtype.ext (hg _ _ (by money only [hi,ht j]))
    exfalso
    have hn := norm_grid hd (sub_ne_zero.mpr hne)
    rw [← dist_eq_norm] at hn
    have hu (k : s) : dist P (t k).val ≤ 1/(4*n) := by money only [hr k,ht k]
    money only [hn, hu i, hu j, dist_triangle_left (t i).val (t j).val P, NeZero.pos n]
  change #s ≤ 8^2
  simpa only [Fintype.card_coe, Grid.card] using Fintype.card_le_of_injective _ hf

@[money_unfold] def buffer (ε R : ℝ) := ε * R / 10^6

lemma padding {d : ℕ} (p : ι → Grid d) (he : 0 < ε) (he' : ε < 1)
    (hR : 0 < R) (hR' : R ≤ 1) :
    ∃ (label : Grid d → Grid d) (bad : Finset ι),
      (∀ t : Grid d, dist t.val (label t).val ≤ R) ∧
      (#bad : ℝ) ≤ ε / 2 * Fintype.card ι ∧
      ∀ i ∉ bad, ∀ t : Grid d, dist (p i).val t.val ≤ buffer ε R → label (p i) = label t := by
  let n := ⌈1/R⌉₊
  let m := ⌈128/ε⌉₊
  let : NeZero n := ⟨by money⟩
  let : NeZero m := ⟨by money⟩
  let b := buffer ε R
  let r (j : Fin m) := 1/(16*n : ℝ) + j.val * (4*b)
  have hr (j) : r j + b ≤ 1/(4*n) := by money [j.isLt]
  have hg (i j) (h : |r i - r j| ≤ 2*b) : i = j := by
    have : r i - r j = ((i.val : ℝ) - j.val) * (4*b) := by unfold r; ring
    rw [this] at h
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with l|l|l
    · money only [he,hR,h,l]
    · exact l
    · money only [he,hR,h,l]
  let o i j := flagged n (p i).val (r j) b
  obtain ⟨j,hj⟩ := by_rows o (fun i => few (p i).val _ _ (n := n) hr hg)
  let code (t : Grid d) (a : Grid (8*n)) := dist t.val a.val ≤ r j
  let label t := Function.invFun code (code t)
  refine ⟨label,({i | o i j} : Finset ι), ?_, by money only [he,hj], ?_⟩
  · intro t
    obtain ⟨a,ha⟩ := grid_cover (8*n) t.val
    have ht : dist t.val a.val ≤ r j := ha.trans (by money only [he,hR])
    have heq : code (label t) = code t := Function.invFun_eq (by exact ⟨_,rfl⟩)
    have ht' : dist (label t).val a.val ≤ r j :=
      show code (label t) a by rw [heq]; exact ht
    money only [ht,ht',hr j,hR,hR',he,dist_triangle_right t.val (label t).val a.val]
  · intro i hi t hd
    apply congrArg (Function.invFun code)
    funext a
    have : b < |dist (p i).val a.val - r j| :=
      lt_of_not_ge (fun h => hi (mem_filter.mpr ⟨mem_univ _,a,h⟩))
    apply propext
    unfold code
    constructor <;> intro h <;>
      money -zeta only [this,h,(show dist (p i).val t.val ≤ b from hd),
        abs_dist_sub_le (p i).val t.val a.val]

end OAI.NumberTheory.ShaFiniteness.Jets
