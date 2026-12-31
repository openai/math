module

public import OAI.NumberTheory.Langlands.PolygonMore
import OAI.NumberTheory.Langlands.Extensions.Multiset.Energy
import OAI.NumberTheory.Langlands.WD.GradePrimitive
import OAI.NumberTheory.Langlands.RootsExact
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.Extensions.Multiset.Spread

/-!
# Numerical invariants of monodromy

Grades as a multiset. Rank of every N power via block sizes, also directly
via the grades. Square sum of grades.
-/

public section

open OAI.NumberTheory.Langlands.Extensions

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WD
open Multiset

private lemma count_blockGrades (m : ℕ) (j : ℤ) :
    (blockGrades (m+1)).count j = if HasGrade m j then 1 else 0 := by
  have hn : (blockGrades (m+1)).Nodup := by
    unfold blockGrades tabulate
    refine (nodup_range _).map ?_
    intro a b h
    dsimp at h; omega
  have hm : j ∈ blockGrades (m+1) ↔ HasGrade m j := by
    rw [blockGrades, mem_tabulate, ← hasGrade_neg, hasGrade_iff]
    exact ⟨fun ⟨i, hi, e⟩ => ⟨⟨i, hi⟩, by dsimp; omega⟩,
      fun ⟨i, e⟩ => ⟨i, i.isLt, by omega⟩⟩
  split_ifs with h
  · exact count_eq_one_of_mem hn (hm.mpr h)
  · exact count_eq_zero.mpr (mt hm.mp h)

lemma blockGrades_zero : blockGrades 0 = 0 := rfl

lemma blockGrades_one : blockGrades 1 = {0} := rfl

lemma blockGrades_step (d : ℕ) :
    blockGrades (d+2) = (-(d+1 : ℤ)) ::ₘ ((d+1 : ℤ) ::ₘ blockGrades d) := by
  have t (f : ℕ → ℤ) : tabulate 1 f = {f 0} := rfl
  unfold blockGrades
  rw [show d+2 = 1+d+1 by omega, tabulate_add, tabulate_add, t, t,
    singleton_add, cons_add, add_comm (tabulate ..), singleton_add]
  congr 1
  · omega
  congr 1
  · omega
  exact tabulate_congr (by intros; omega)

lemma blockGrades_sq (d : ℕ) :
    ((blockGrades d).map fun j : ℤ => 3 * (j : ℝ)^2).sum = (d : ℝ)^3 - d := by
  induction d using Nat.twoStepInduction with
  | zero => simp [blockGrades_zero]
  | one => simp [blockGrades_one]
  | more d ih =>
    rw [blockGrades_step, map_cons, map_cons, sum_cons, sum_cons, ih]
    push_cast
    ring

lemma blockGrades_filter (d m : ℕ) :
    ((blockGrades d).filter ((m : ℤ) ≤ ·)).card +
      ((blockGrades d).filter ((m : ℤ) < ·)).card = d - m := by
  induction d using Nat.twoStepInduction with
  | zero => simp [blockGrades_zero]
  | one => cases m <;> simp [blockGrades_one, filter_singleton]; omega
  | more d ih =>
    rw [blockGrades_step, filter_cons_of_neg _ (by omega), filter_cons,
      filter_cons_of_neg _ (by omega), filter_cons]
    split_ifs <;> simp only [card_add, card_zero, card_singleton] <;> omega

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W] (D : WD k W)

lemma sum_sizes {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    (D.monoSizes.map f).sum =
      ∑ m ∈ Finset.range D.r.dim, Jordan.count D.N 0 m • f (m+1) := by
  simp only [monoSizes, map_bind, sum_bind, map_replicate, sum_replicate]
  rfl

lemma count_grades (j : ℤ) : D.grades.count j = (D.gr j).dim := by
  rw [grades, count_bind, sum_sizes, D.dim_gr (D.N_pow_large le_rfl), gradeLengths,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [count_blockGrades]
  split_ifs <;> simp [dim_top]


lemma mem_grades {j} : j ∈ D.grades ↔ 0 < (D.gr j).dim := by
  rw [← count_grades, count_pos]

lemma abs_lt_of_mem_grades {j} (hj : j ∈ D.grades) : |j| < D.r.dim :=
  lt_of_not_ge fun h => (D.mem_grades.mp hj).ne' (D.dim_gr_large h)

lemma grades_sq :
    (D.grades.map fun j : ℤ => 3 * (j : ℝ)^2).sum =
    (D.monoSizes.map fun d : ℕ => (d : ℝ)^3 - d).sum := by
  simp only [grades, map_bind, sum_bind, blockGrades_sq]

lemma mem_of_size {d} (hd : d ∈ D.monoSizes) :
    0 < d ∧ 1 - (d : ℤ) ∈ D.grades ∧ ((d : ℤ) - 1) ∈ D.grades := by
  have h : 0 < d := by
    obtain ⟨m, _, hd⟩ := mem_bind.mp hd
    rw [(mem_replicate.mp hd).2]
    exact Nat.succ_pos m
  exact ⟨h, mem_bind.mpr ⟨d, hd, mem_tabulate.mpr ⟨0, h, by simp⟩⟩,
    mem_bind.mpr ⟨d, hd, mem_tabulate.mpr ⟨d-1, by omega, by omega⟩⟩⟩

lemma neg_mem_of_mem_grades {j} (hj : j ∈ D.grades) : -j ∈ D.grades := by
  simpa only [mem_grades, dim_gr_neg] using (D.mem_grades.mp hj)

lemma gradesCDF (j : ℤ) :
    (D.grades.filter (· ≤ j)).card = Module.finrank k (D.fil j) := by
  obtain ⟨a, ha, haj⟩ : ∃ a, a ≤ -(D.r.dim : ℤ) ∧ a ≤ j := ⟨_, min_le_left .., min_le_right ..⟩
  induction j, haj using Int.leInduction with
  | base =>
    rw [D.fil_low ha, finrank_bot, card_eq_zero]
    exact filter_eq_nil.mpr fun _ hb => by have := abs_lt.mp (D.abs_lt_of_mem_grades hb); omega
  | succ j _ ih =>
    have h : D.grades.filter (· ≤ j+1) =
        D.grades.filter (· ≤ j) + replicate ((D.gr (j+1)).dim) (j+1) := by
      ext x
      simp only [count_add, count_filter, count_grades, count_replicate]
      split_ifs <;> subst_vars <;> omega
    rw [h, card_add, card_replicate, ih]
    change (D.filRep j).dim + _ = (D.filRep (j+1)).dim
    rw [(D.ses_gr (j+1)).dim, add_sub_cancel_right]

lemma card_grades : D.grades.card = D.r.dim := by
  have h := D.gradesCDF (D.r.dim : ℤ)
  rw [filter_eq_self.mpr (fun _ hj => by have := abs_lt.mp (D.abs_lt_of_mem_grades hj); omega),
    D.fil_high (by omega), finrank_top] at h
  exact h

lemma sum_monoSizes :
    (D.monoSizes.map (fun d => d)).sum = D.r.dim := by
  simpa only [grades, card_bind, blockGrades, Function.comp_def, card_tabulate] using D.card_grades

lemma rank_sizes (m : ℕ) :
    Module.finrank k (LinearMap.range (D.N ^ m)) =
      (D.monoSizes.map (· - m)).sum := by
  have e : Module.finrank k (LinearMap.ker (D.N ^ m)) =
      (D.monoSizes.map (min m)).sum := by
    have e := Jordan.nullity_eq_sum D.N 0 (show _ ≤ D.r.dim from le_rfl) m
    rw [Jordan.nullity, Module.End.genEigenspace_nat, zero_smul, sub_zero] at e
    rw [e, sum_sizes]
    simp [mul_comm]
  apply add_right_cancel (b := (D.monoSizes.map (min m)).sum)
  rw [← e, LinearMap.finrank_range_add_finrank_ker, e, ← sum_map_add]
  exact (D.sum_monoSizes.symm.trans (congrArg sum (map_congr rfl (by intros; omega))))

lemma rank_grades (m : ℕ) :
    Module.finrank k (LinearMap.range (D.N ^ m)) =
      (D.grades.filter ((m : ℤ) ≤ ·)).card +
      (D.grades.filter ((m : ℤ) < ·)).card := by
  simp only [rank_sizes, grades, filter_bind, card_bind, ← sum_map_add, Function.comp_def,
    blockGrades_filter]


open WeilDegree

/-- Spectra tagged with monodromy grade. -/
noncomputable def gradedRoots (g : W) : Multiset (ℤ × k) :=
  (D.grades.dedup).bind fun j => ((D.gr j).roots g).map (Prod.mk j)

variable [IsAlgClosed k] (g : W)

private lemma bind_at {α : Type*} (f : ℤ → Multiset α) (t : Multiset ℤ)
    (ht : t.Nodup) (j : ℤ) :
    (t.bind fun i => if i = j then f i else 0) =
      if j ∈ t then f j else 0 := by
  induction t using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [nodup_cons] at ht
    rw [cons_bind, ih ht.2]
    by_cases e : a = j
    · subst a; simp [ht.1]
    · simp [e, Ne.symm e]

lemma gradedRoots_filter (j : ℤ) :
    ((D.gradedRoots g).filter fun t => t.1 = j) = ((D.gr j).roots g).map (Prod.mk j) := by
  let f i := ((D.gr i).roots g).map (Prod.mk i)
  rw [gradedRoots, filter_bind]
  have s (i : ℤ) : ((f i).filter fun t => t.1 = j) = if i = j then f i else 0 := by
    by_cases e : i = j <;> simp [f, filter_map, e]
  change (D.grades.dedup.bind fun i => ((f i).filter fun t => t.1 = j)) = f j
  rw [funext s, bind_at _ _ (nodup_dedup _)]
  split_ifs with h
  · rfl
  · rw [mem_dedup, mem_grades] at h
    exact (card_eq_zero.mp (by simpa [f] using h)).symm

lemma mem_gradedRoots (j : ℤ) (x : k) :
    (j, x) ∈ D.gradedRoots g ↔ x ∈ (D.gr j).roots g := by
  have e := congrArg ((j, x) ∈ ·) (D.gradedRoots_filter g j)
  simpa using e

lemma grade_map : (D.gradedRoots g).map Prod.fst = D.grades := by
  ext j
  rw [count_map, filter_congr (fun _ _ => eq_comm), gradedRoots_filter, card_map,
    FRep.card_roots, count_grades]

lemma grade_abs_lt {t} (ht : t ∈ D.gradedRoots g) : |t.1| < D.r.dim :=
  D.abs_lt_of_mem_grades (by rw [← D.grade_map g]; exact mem_map_of_mem _ ht)

lemma gradedRootsCDF (j : ℤ) :
    ((D.gradedRoots g).filter fun t => t.1 ≤ j).map Prod.snd =
      (D.r.sub (D.filSub j)).roots g := by
  classical
  obtain ⟨a, ha, haj⟩ : ∃ a, a ≤ -(D.r.dim : ℤ) ∧ a ≤ j := ⟨_, min_le_left .., min_le_right ..⟩
  induction j, haj using Int.leInduction with
  | base =>
    rw [D.filSub_low ha, D.r.sub_bot.roots, filter_eq_nil.mpr, map_zero]
    · simp
    · exact fun _ ht => not_le.mpr (ha.trans_lt (abs_lt.mp (D.grade_abs_lt g ht)).1)
  | succ j _ ih =>
    have h : ((D.gradedRoots g).filter fun t => t.1 ≤ j+1) =
        ((D.gradedRoots g).filter fun t => t.1 ≤ j) +
        ((D.gradedRoots g).filter fun t => t.1 = j+1) := by
      ext x
      simp only [count_add, count_filter]
      split_ifs <;> omega
    rw [h, map_add, ih, gradedRoots_filter, map_map]
    simpa using ((D.ses_gr (j+1)).roots g).symm

lemma roots_map : (D.gradedRoots g).map Prod.snd = D.r.roots g := by
  have e := D.gradedRootsCDF g (D.r.dim : ℤ)
  rw [filter_eq_self.mpr (fun _ ht => (abs_lt.mp (D.grade_abs_lt g ht)).2.le),
    D.filSub_high (by omega), D.r.sub_top.roots] at e
  exact e

private lemma roots_gr_neg (hg : deg g = 1) (j : ℤ) :
    (D.gr (-j)).roots g = ((D.gr j).roots g).map ((q W : k)^j * ·) := by
  rw [(D.gr_neg j).roots, FRep.tateWeil, FRep.unram, FRep.roots_twist]
  simp [hg]

lemma reflect_gradedRoots (hg : deg g = 1) :
    ((D.gradedRoots g).map fun t : ℤ × k => (-t.1, (q W : k)^t.1 * t.2)) = D.gradedRoots g := by
  let f (t : ℤ × k) := (-t.1, (q W : k)^t.1 * t.2)
  have step (j : ℤ) :
      (((D.gradedRoots g).map f).filter fun t => t.1 = -j) =
        ((D.gradedRoots g).filter fun t => t.1 = -j) := by
    rw [filter_map]
    simp [f, gradedRoots_filter, roots_gr_neg D g hg]
  classical
  ext x
  simpa [count_filter] using congrArg (count x) (step (-x.1))


lemma grades_majorized (hg : deg g = 1)
    (s : k → ℝ) (hs : ∀ x ∈ D.r.roots g, ∀ j : ℤ, s ((q W : k)^j * x) = j + s x) :
    (D.grades.map Int.cast).MajorizedBy ((D.r.roots g).map s).spread := by
  let refl (t : ℤ × k) := (-t.1, (q W : k)^t.1 * t.2)
  have e : (D.gradedRoots g).map (s ∘ Prod.snd) = (D.r.roots g).map s := by
    rw [← D.roots_map, map_map]
  have e' : (D.gradedRoots g).map ((s ∘ Prod.snd) ∘ refl) = (D.r.roots g).map s := by
    rw [← map_map, show (D.gradedRoots g).map refl = _ from D.reflect_gradedRoots g hg, e]
  have h := differences_majorizedBy e' e
  rw [← D.grade_map g, map_map]
  refine (map_congr rfl ?_) ▸ h
  intro t ht
  have hx : t.2 ∈ D.r.roots g := by rw [← D.roots_map]; exact mem_map_of_mem _ ht
  simp [refl, hs _ hx]

end OAI.NumberTheory.Langlands.WD


namespace OAI.NumberTheory.Langlands.Extensions.Multiset.MajorizedBy
open _root_.Multiset

variable {R : Type*} [LinearOrder R] [AddCommGroup R] [IsOrderedAddMonoid R]
  {L H : Multiset R}

lemma bounds (h : L.MajorizedBy H) {x} (hx : x ∈ L) :
    H.orderStat 0 ≤ x ∧ x ≤ H.orderStat (H.card - 1) := by
  rw [← lowSum_one, ← highSum_one]
  exact ⟨(h.low 1).trans (by simpa using lowSum_le_sum (singleton_le.mpr hx)),
    (show _ ≤ L.highSum 1 by simpa using sum_le_highSum (singleton_le.mpr hx)).trans (h.high 1)⟩

end OAI.NumberTheory.Langlands.Extensions.Multiset.MajorizedBy

namespace OAI.NumberTheory.Langlands.WD
open Multiset

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W] (D : WD k W)

lemma nil_bound {H : Multiset ℝ} (h : (D.grades.map Int.cast).MajorizedBy H.spread) :
    D.N ^ (⌊H.orderStat (H.card - 1) - H.orderStat 0⌋₊ + 1) = 0 := by
  apply (D.N_pow_eq_zero_iff_gr _).mpr
  intro j hj
  by_contra! e
  have hm := D.mem_grades.mpr (Nat.pos_of_ne_zero e)
  have hm' : |j| ∈ D.grades := by
    cases abs_choice j with
    | inl e => exact e.symm ▸ hm
    | inr e => rw [e]; exact D.neg_mem_of_mem_grades hm
  have hc : 0 < H.card := by
    rw [← card_spread, ← h.card_eq, card_map]
    exact card_pos_iff_exists_mem.mpr ⟨_, hm⟩
  have hi := (h.bounds (mem_map_of_mem _ hm')).2
  rw [card_spread, orderStat_spread (by omega), tsub_self] at hi
  refine (Nat.lt_floor_add_one _).not_ge (le_trans ?_ hi)
  exact_mod_cast hj

lemma grade_zero_of_N (hn : D.N = 0) {j} (hj : j ∈ D.grades) : j = 0 := by
  by_contra hj'
  exact (D.mem_grades.mp hj).ne'
    ((D.N_pow_eq_zero_iff_gr 1).mp (by simpa using hn) j
      (by rcases abs_choice j with e | e <;> have := abs_nonneg j <;> omega))

open WeightMonodromy

lemma size_bound {w : ℝ} {H : Multiset ℝ}
    (h : (D.grades.map fun j : ℤ => (w - j)/2).MajorizedBy H)
    {d} (hd : d ∈ D.monoSizes) :
    (d : ℝ) - 1 ≤ min (w - 2 * H.orderStat 0) (2 * H.orderStat (H.card - 1) - w) := by
  obtain ⟨-, ha, hb⟩ := D.mem_of_size hd
  have lo := (h.bounds (mem_map_of_mem _ hb)).1
  have hi := (h.bounds (mem_map_of_mem _ ha)).2
  push_cast at lo hi
  exact le_min (by linarith) (by linarith)

lemma cubic_eq (w : ℝ) :
    cubic D.monoSizes = sqBound (D.grades.map fun j : ℤ => (w - j)/2) w := by
  rw [cubic, ← D.grades_sq, sqBound, map_map, ← sum_map_mul_left]
  refine congrArg sum (map_congr rfl fun j _ => ?_)
  dsimp
  ring

end OAI.NumberTheory.Langlands.WD

namespace OAI.NumberTheory.Langlands.WeightMonodromy
open Multiset

variable [PeriodRings] [LocalWDData] {p : ℕ} [Fact p.Prime]
  {F : Type} [Field F] [NumberField F]
  {X : FRep (QpBar p) (AbsGal F)}
  {v : FinPlace F} {g : LocalWeil v.Comp} {i : QpBar p →+* ℂ}

lemma cubicBounds_of_grades {w : ℝ}
    (maj : (X.wdExponents v g i).MajorizedBy X.meanHT)
    (pure : X.wdExponents v g i = (X.wd v).grades.map fun j : ℤ => (w - j)/2) :
    CubicBounds X v g i w := by
  have hc : X.meanHT.card = X.dim := card_tabulate
  have cu : cubic (X.wd v).monoSizes = sqBound (X.wdExponents v g i) w := by
    rw [pure]; exact (X.wd v).cubic_eq w
  constructor
  · intro d hd
    rw [pure] at maj
    simpa only [hc] using (X.wd v).size_bound maj hd
  · rw [cu]
    exact mul_le_mul_of_nonneg_left (maj.sum_sq_le _) (by norm_num)
  · rw [cu, sqBound, sqBound, mul_right_inj' (by norm_num : (12 : ℝ) ≠ 0)]
    exact maj.sum_sq_eq_iff _

end OAI.NumberTheory.Langlands.WeightMonodromy
