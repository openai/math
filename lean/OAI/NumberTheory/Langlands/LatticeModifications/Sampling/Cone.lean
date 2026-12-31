module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith

/-!
# Hierarchical test depths

For Paper 4, sm:tests, work with a single convex domain in `Fin r → ℝ`: the union
of all prefix depth cones extended by zeros. `Level m` means that precisely
the first `m` cuts are being tested.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open Set Filter
open scoped Topology

structure Cone (r : ℕ) where
  bound : ℝ
  ratio : ℝ
  bound_pos : 0 < bound
  one_le : 1 ≤ ratio

namespace Cone

variable {r : ℕ} (C : Cone r)

/-- Stratum of depth vectors with precisely the first `m` depths strictly positive. -/
structure Level (m : ℕ) (t : Fin r → ℝ) : Prop where
  num : m ≤ r
  pos {i : Fin r} : i.val < m → 0 < t i
  zero {i : Fin r} : m ≤ i.val → t i = 0
  bound (i : Fin r) : t i < C.bound
  gap {i j : Fin r} : i < j → i.val < m → C.ratio * t j < t i

/-- All hierarchical depth tests; includes the origin (no cuts). -/
def dom : Set (Fin r → ℝ) := {t | ∃ m, C.Level m t}

lemma origin : C.Level 0 0 where
  num := Nat.zero_le _
  pos h := (Nat.not_lt_zero _ h).elim
  zero _ := rfl
  bound _ := C.bound_pos
  gap _ h := (Nat.not_lt_zero _ h).elim

variable {C} {m n : ℕ} {t u : Fin r → ℝ}

namespace Level

lemma mem (h : C.Level m t) : t ∈ C.dom := ⟨_, h⟩

lemma nonneg (h : C.Level m t) (i) : 0 ≤ t i :=
  (lt_or_ge i.val m).elim (fun hi => (h.pos hi).le) (fun hi => (h.zero hi).ge)

lemma gap_le (h : C.Level m t) {i j} (hij : i < j) : C.ratio * t j ≤ t i := by
  rcases lt_or_ge i.val m with hi | hi
  · exact (h.gap hij hi).le
  rw [h.zero hi, h.zero (hi.trans (Fin.le_def.mp hij.le)), mul_zero]

lemma anti (h : C.Level m t) : Antitone t := by
  intro i j hij
  obtain rfl | h' := hij.eq_or_lt
  · exact le_rfl
  exact (le_mul_of_one_le_left (h.nonneg j) C.one_le).trans (h.gap_le h')

lemma combo (h : C.Level m t) (h' : C.Level n u) (hle : n ≤ m)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a+b=1) :
    C.Level m (a • t + b • u) where
  num := h.num
  pos hi := add_pos_of_pos_of_nonneg (mul_pos ha (h.pos hi))
    (mul_nonneg hb (h'.nonneg _))
  zero hi := by simp [h.zero hi, h'.zero (hle.trans hi)]
  bound i := by
    calc a * t i + b * u i
      _ < a * C.bound + b * C.bound :=
        add_lt_add_of_lt_of_le (by gcongr; apply h.bound) (by gcongr; exact (h'.bound _).le)
      _ = _ := by rw [← add_mul, hab, one_mul]
  gap {i j} hij hi := by
    calc C.ratio * (a * t j + b * u j)
      _ = a * (C.ratio * t j) + b * (C.ratio * u j) := by ring
      _ < a * t i + b * u i :=
        add_lt_add_of_lt_of_le (by gcongr; exact h.gap hij hi)
          (by gcongr; exact h'.gap_le hij)

end Level

lemma convex (C : Cone r) : Convex ℝ C.dom := by
  apply convex_iff_forall_pos.mpr
  rintro t ⟨m, hm⟩ u ⟨n, hn⟩ a b ha hb hab
  rcases le_total n m with h | h
  · exact (hm.combo hn h ha hb.le hab).mem
  rw [add_comm]
  exact (hn.combo hm h hb ha.le (by rwa [add_comm])).mem

namespace Level

/-- Nearby vectors satisfy all the strict inequalities of the given stratum. -/
lemma eventually_strict (h : C.Level m t) :
    ∀ᶠ u in 𝓝 t, (∀ i, u i < C.bound) ∧ ∀ i : Fin r, i.val < m →
      0 < u i ∧ ∀ j, i < j → C.ratio * u j < u i := by
  apply Eventually.and
  · exact eventually_all.mpr fun i =>
      (continuous_apply i).continuousAt.eventually (gt_mem_nhds (h.bound i))
  refine eventually_all.mpr fun i => eventually_imp_distrib_left.mpr fun hi => ?_
  apply Eventually.and
  · exact (continuous_apply i).continuousAt.eventually (lt_mem_nhds (h.pos hi))
  refine eventually_all.mpr fun j => eventually_imp_distrib_left.mpr fun hij => ?_
  exact (continuous_const.mul (continuous_apply j)).continuousAt.eventually_lt
    (continuous_apply i).continuousAt (h.gap hij hi)

lemma eventually_full (h : C.Level r t) : ∀ᶠ u in 𝓝 t, C.Level r u := by
  filter_upwards [h.eventually_strict] with u hu
  exact ⟨le_rfl, fun hi => (hu.2 _ hi).1, fun {i} hi => (i.isLt.not_ge hi).elim, hu.1,
    fun hij hi => (hu.2 _ hi).2 _ hij⟩

lemma eventually_next (h : C.Level m t) (hm : m < r) :
    ∀ᶠ u in 𝓝 t, 0 < u ⟨m,hm⟩ →
      (∀ i : Fin r, m+1 ≤ i.val → u i = 0) → C.Level (m+1) u := by
  filter_upwards [h.eventually_strict] with u hu hpos hz
  refine ⟨hm, ?_, hz _, hu.1, ?_⟩
  · intro i hi
    obtain hi' | hi' := (Nat.le_of_lt_succ hi).lt_or_eq
    · exact (hu.2 i hi').1
    have : i = ⟨m,hm⟩ := Fin.ext hi'
    exact this ▸ hpos
  intro i j hij hi
  obtain hi' | hi' := (Nat.le_of_lt_succ hi).lt_or_eq
  · exact (hu.2 i hi').2 j hij
  have : i = ⟨m,hm⟩ := Fin.ext hi'
  subst i
  rw [hz j hij, mul_zero]
  exact hpos

end Level

/-- Raise depth `m` by `s`, and earlier depths by `a*s`. -/
def step (m : ℕ) (t : Fin r → ℝ) (a s : ℝ) : Fin r → ℝ :=
  fun i => t i + (if i.val < m then a else if i.val = m then 1 else 0) * s

lemma step_nonneg (m : ℕ) (t : Fin r → ℝ) {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) :
    t ≤ step m t a s := by
  intro i
  apply le_add_of_nonneg_right (mul_nonneg ?_ hs)
  split_ifs <;> first | assumption | exact le_rfl | exact zero_le_one

lemma tendsto_step (m : ℕ) (t : Fin r → ℝ) (a : ℝ) :
    Tendsto (step m t a) (𝓝[>] 0) (𝓝 t) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds
  have : Continuous (step m t a) :=
    continuous_pi fun _ => continuous_const.add (continuous_const.mul continuous_id)
  have h : step m t a 0 = t := by ext; simp [step]
  simpa [h] using this.tendsto 0

lemma Level.step (h : C.Level m t) (hm : m < r) (a : ℝ) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), C.Level (m+1) (step m t a s) := by
  filter_upwards [(tendsto_step m t a).eventually (h.eventually_next hm),
    self_mem_nhdsWithin] with s h' hs
  apply h'
  · simpa [Cone.step, h.zero (i := ⟨m,hm⟩) le_rfl] using (hs : 0 < s)
  · intro i hi
    change m < i.val at hi
    simp [Cone.step, hi.not_gt, hi.ne', h.zero hi.le]

lemma Level.to_base (h : C.Level r t) (hr : 0 < r) :
    ∃ x d, C.Level (r-1) x ∧ 0 < d ∧ ∀ i, t i = x i + d := by
  let l : Fin r := ⟨r-1, by omega⟩
  have hd := h.pos l.isLt
  refine ⟨fun i => t i - t l, t l, ⟨by omega, ?_, ?_, ?_, ?_⟩, hd,
    fun i => (sub_add_cancel _ _).symm⟩
  · intro i hi
    exact sub_pos.mpr ((le_mul_of_one_le_left hd.le C.one_le).trans_lt
      (h.gap (show i < l from hi) i.isLt))
  · intro i hi
    have : i = l := Fin.ext (show i.val = r-1 by omega)
    simp [this]
  · intro i
    exact (sub_le_self _ hd.le).trans_lt (h.bound i)
  intro i j hij _
  linarith [h.gap hij i.isLt, le_mul_of_one_le_left hd.le C.one_le]

lemma Level.step_base (h : C.Level (r-1) t) (hr : 0 < r) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), C.Level r (fun i => t i + s) := by
  filter_upwards [h.step (by omega) 1] with s hs
  have : Cone.step (r-1) t 1 s = fun i => t i + s := by
    ext i
    unfold Cone.step
    split_ifs <;> simp
    omega
  rwa [this, Nat.sub_add_cancel hr] at hs

lemma full_near_origin (C : Cone r) :
    ∃ᶠ t in 𝓝 (0 : Fin r → ℝ), C.Level r t := by
  suffices h : ∀ m ≤ r, ∃ᶠ t in 𝓝 (0 : Fin r → ℝ), C.Level m t from h _ le_rfl
  intro m hm
  induction m with
  | zero =>
    exact fun H => H.self_of_nhds C.origin
  | succ m ih =>
    intro H
    obtain ⟨t, ht, Ht⟩ := ((ih (by omega)).and_eventually H.eventually_nhds).exists
    obtain ⟨s, h1, h2⟩ := (((tendsto_step m t 0).eventually Ht).and (ht.step hm 0)).exists
    exact h1 h2

end Cone
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
