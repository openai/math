module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Tray

/-!
# Filling a detector bank from worker stock
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open Real

/-! Short recuts -/

namespace Coal
variable (m : Micro)
abbrev Short := {j : m.Recut // j.val < 1}
def total : ℝ := ∑ j : Short m, m.prob j.val.val

private lemma sub_mem {j} (h : j ∈ m.recuts) (h' : 1 ≤ j) :
    j - 1 ∈ m.recuts := by
  unfold Micro.recuts at *
  obtain ⟨⟨i,x⟩, -, rfl⟩ := Finset.mem_image.mp h
  dsimp at h' ⊢
  obtain ⟨_|i, hi⟩ := i
  · simp only [Nat.cast_zero, add_zero] at h'
    exact False.elim ((Int.fract_lt_one _).not_ge h')
  · refine Finset.mem_image.mpr ⟨(⟨i, by omega⟩, x), Finset.mem_univ _, ?_⟩
    simp [← add_assoc]

lemma total_bound : 1 - exp (-1/2) ≤ total m := by
  let Large := {j : m.Recut // ¬ j.val < 1}
  let down (j : Large) : m.Recut := ⟨j.val.val-1, sub_mem m j.val.property (not_lt.mp j.2)⟩
  have inj : Function.Injective down := fun a b h => Subtype.ext (Subtype.ext
    (sub_left_inj.mp (congrArg Subtype.val h)))
  have full : ∑ j : m.Recut, m.prob j.val = 1 :=
    (Finset.sum_attach ..).trans m.sum_prob
  have : ∑ j : Large, m.prob j.val.val ≤ exp (-1/2) :=
    calc
      _ = ∑ j : Large, m.prob (down j).val * exp (-1/2) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← m.prob_add]
        simp [down]
      _ = (∑ i ∈ Finset.univ.image down, m.prob i.val) * exp (-1/2) := by
        rw [Finset.sum_image inj.injOn, Finset.sum_mul]
      _ ≤ (∑ i : m.Recut, m.prob i.val) * exp (-1/2) := by
        gcongr
        · exact Finset.subset_univ _
      _ = _ := by rw [full, one_mul]
  have h : total m + ∑ j : Large, m.prob j.val.val = 1 :=
    (Fintype.sum_subtype_add_sum_subtype (fun j : m.Recut => j.val < 1)
      (fun j => m.prob j.val)).trans full
  linarith

lemma total_pos : 0 < total m :=
  (sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))).trans_le (total_bound m)

variable {m}
variable {Leg : Type} [Fintype Leg] (c : ClockData Leg)
abbrev Tag := Option c.Summand

def share (k : ℕ) : ℝ :=
  (2^(k+2))⁻¹ / Fintype.card c.Variant

def size : ℝ := Fintype.card (Tag c)

omit [Fintype Leg] in
lemma size_pos : 0 < size c := Nat.cast_pos.mpr Fintype.card_pos

def factor (k : ℕ) : ℝ :=
  min 1 (share c k * (1 - exp (-1/2)))

lemma factor_pos (k) : 0 < factor c k := by
  have : 0 < 1 - exp (-1/2) := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
  unfold factor share
  have : 0 < (Fintype.card c.Variant:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  positivity

def amount (k : ℕ) (x : Chip) (n : ℝ) : ℝ := factor c k * x.width / n

lemma amount_pos {n} (k x) (hn : 0 < n) : 0 < amount c k x n :=
  div_pos (mul_pos (factor_pos ..) x.width_pos) hn

variable {c} {w : Stock m} {x : Chip} {k : Fin m.trunc} {n : ℝ}

private lemma maxUsage_ge (l : w.Leaf) (hc : w.chip l = x)
    (hk : (w.worker l).1 = k) (r : c.WorkerRow m) :
    share c k.val * x.width * m.prob r.2.2.val ≤ Tray.maxUsage w l r := by
  let i := w.worker l
  have hf : ((2:ℝ)^(k.val+2))⁻¹ ≤ m.frac i := by
    have pos : 0 < 1 - ((2:ℝ)^m.trunc)⁻¹ :=
      sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) m.trunc_pos.ne'))
    rw [Micro.frac, show i.1 = k from hk, le_div_iff₀ pos]
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
  have hs : share c k.val * x.width ≤ c.variantWidth x m i := by
    unfold ClockData.variantWidth share
    rw [mul_comm, ← mul_div_assoc]
    gcongr
  unfold Tray.maxUsage
  rw [hc]
  calc
    _ ≤ c.variantWidth x m i * m.prob _ := mul_le_mul_of_nonneg_right hs (by positivity)
    _ ≤ c.workerW x m i _ * m.workerAmp := by
      rw [← ClockData.workerW_width]
      exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
        (neg_nonpos.mpr (m.recut_bounds r.2.2.2).1))
    _ ≤ _ := mul_le_mul_of_nonneg_right (m.le_wt (c.workerW_pos ..)) m.workerAmp_pos.le

end Coal

open Coal

variable {Leg : Type} {m : Micro}

structure Crew (w : Stock m) (k : Fin m.trunc) (x : Chip) (n : ℝ) (multi : Bool) where
  main : w.Leaf
  side : w.Leaf
  chip : w.chip main = x
  chip' : w.chip side = x
  worker : w.worker main = (k, true)
  worker' : w.worker side = (k, !multi)
  pos : 0 < n

namespace Crew
variable {w : Stock m} {k : Fin m.trunc} {x : Chip} {n : ℝ} {multi : Bool}
  (h : Crew w k x n multi) [Fintype Leg] (c : ClockData Leg)

def tray : Tray c w where
  Slot := Tag c × Short m
  leaf z := z.1.elim h.main (fun _ => h.side)
  row z := (none, z.1.getD none, z.2.val)
  wt z := amount c k.val x n / size c / total m * m.prob z.2.val.val
  wt_pos _ := mul_pos (div_pos (div_pos (amount_pos _ _ _ h.pos) (size_pos _))
    (total_pos m)) (m.prob_pos _)

private lemma wt_le (z : (h.tray c).Slot) :
    (h.tray c).wt z ≤
      Tray.maxUsage w ((h.tray c).leaf z) ((h.tray c).row z) / n / size c := by
  have hc : w.chip ((h.tray c).leaf z) = x := by
    rcases z with ⟨_|v,j⟩
    · exact h.chip
    · exact h.chip'
  have hk : (w.worker ((h.tray c).leaf z)).1 = k := by
    rcases z with ⟨_|v,j⟩
    · exact congrArg Prod.fst h.worker
    · exact congrArg Prod.fst h.worker'
  have hp := h.pos
  have hs := size_pos c
  have : factor c k.val / total m ≤ share c k.val := by
    rw [div_le_iff₀ (total_pos m)]
    refine (min_le_right ..).trans ?_
    exact mul_le_mul_of_nonneg_left (total_bound m) (by unfold share; positivity)
  let j := ((h.tray c).row z).2.2.val
  calc
    _ = (factor c k.val / total m * x.width * m.prob j) / n / size c := by
      change (factor c k.val * x.width / n / size c / total m * m.prob j) = _
      ring
    _ ≤ (share c k.val * x.width * m.prob j) / n / size c := by gcongr
    _ ≤ _ := by gcongr; exact maxUsage_ge _ hc hk _

lemma usage_le (l r) : (h.tray c).usage l r ≤ Tray.maxUsage w l r / n := by
  classical
  unfold Tray.usage
  let t := h.tray c
  let f (v : Tag c) (j : Short m) :=
    if t.leaf (v,j) = l ∧ t.row (v,j) = r then t.wt (v,j) else 0
  change (∑ z : Tag c × Short m, f z.1 z.2) ≤ _
  rw [Fintype.sum_prod_type]
  have hp := h.pos
  have hs := size_pos c
  refine le_trans (b := ∑ _v : Tag c, Tray.maxUsage w l r / n / size c)
    (Finset.sum_le_sum fun v _ => ?_) ?_
  · by_cases he : ∃ j, t.leaf (v,j) = l ∧ t.row (v,j) = r
    · obtain ⟨j, hj⟩ := he
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
      · unfold f
        rw [ite_eq_left hj, ← hj.1, ← hj.2]
        apply wt_le
      · intro i _ ne
        refine ite_eq_right fun hi => ne ?_
        apply Subtype.ext
        exact congrArg (fun z => z.2.2) (hi.2.trans hj.2.symm)
    · rw [Finset.sum_eq_zero (fun j _ => ite_eq_right (fun h => he ⟨j,h⟩))]
      unfold Tray.maxUsage
      positivity
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change size c * _ ≤ _
    rw [mul_div_cancel₀ _ hs.ne']

lemma fits {I : Type} [Fintype I] (hi : Fintype.card I ≤ n) :
    Tray.Fits (fun _ : I => h.tray c) := by
  intro l r
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hp := h.pos
  calc
    _ ≤ (Fintype.card I:ℝ) * (Tray.maxUsage w l r / n) :=
      mul_le_mul_of_nonneg_left (usage_le ..) (by positivity)
    _ ≤ n * (Tray.maxUsage w l r / n) :=
      mul_le_mul_of_nonneg_right hi (by unfold Tray.maxUsage; positivity)
    _ = _ := mul_div_cancel₀ _ hp.ne'

lemma flow (f : Tag c → ℝ) :
    (∑ z, (h.tray c).wt z * f z.1) =
      amount c k.val x n / size c * ∑ v, f v := by
  change (∑ z : Tag c × Short m,
    amount c k.val x n / size c / total m * m.prob z.2.val.val * f z.1) = _
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  dsimp
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [← total, div_mul_cancel₀ _ (total_pos m).ne']

lemma mass : (h.tray c).mass = amount c k.val x n := by
  have e := h.flow c (fun _ => 1)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e
  exact e.trans (div_mul_cancel₀ _ (size_pos c).ne')

end Crew

variable {c : ClockData Leg} {R : Reel c} {w : Stock m}

structure Blend (k : Hire w R) (g : R.Groups) (i : Option g.Color) (multi : Bool) where
  tag : g.Part i → Tag c
  mix (f : Tag c → ℝ) :
    ∑ j : g.Part i, R.wt m j.val.1 * f (tag j) = g.mass m i / size c * ∑ v, f v
  coarse {j} {b} : multi = true → tag j = some b →
    k.finer j = false ∧ R.summand j.val.1 = b
  fine {j} : tag j = none → k.finer j = true ∧ R.summand j.val.1 = none
  pos : 0 < g.mass m i

def Crew.blend [Fintype Leg] {k : Fin m.trunc} {x n multi}
    (h : Crew w k x n multi)
    {k' : Hire w R} {g : R.Groups} {i} (l : (h.tray c).Layout k' g i) :
    Blend k' g i multi where
  tag j := (l.slot j).1
  mix f := by
    rw [l.mass, h.mass, ← h.flow]
    exact Fintype.sum_equiv l.slot _ _ fun j ↦ by rw [l.wt]
  coarse {j b} hm hb := by
    subst multi
    constructor
    · rw [Hire.finer, l.leaf]
      change (w.worker ((l.slot j).1.elim _ _)).2 = _
      rw [hb]
      exact congrArg Prod.snd h.worker'
    · change (k'.row j).2.1 = b
      rw [l.row]
      change (l.slot j).1.getD none = b
      rw [hb]; rfl
  fine {j} hj := by
    constructor
    · rw [Hire.finer, l.leaf]
      change (w.worker ((l.slot j).1.elim _ _)).2 = _
      rw [hj]
      exact congrArg Prod.snd h.worker
    · change (k'.row j).2.1 = _
      rw [l.row]
      change (l.slot j).1.getD none = _
      rw [hj]; rfl
  pos := by
    rw [l.mass, h.mass]
    exact amount_pos _ _ _ h.pos

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
