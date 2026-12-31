module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Random.Instrument

/-!
# Step and read calculus; finite omission
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Random
open Filter Topology
open scoped RankMetric

section set
variable {T L : Type*}

@[simp] theorem set_same (Y : T → L) (x : T) (a : L) :
    set Y x a x = a := by simp [set]

@[simp] theorem set_other {Y : T → L} {x y : T} {a : L} (h : y ≠ x) :
    set Y x a y = Y y := by simp [set, h]

@[simp] theorem set_cancel (Y : T → L) (x : T) (a b : L) :
    set (set Y x a) x b = set Y x b := by
  funext y; by_cases y = x <;> simp [*]

@[simp] theorem set_self (Y : T → L) (x : T) : set Y x (Y x) = Y := by
  funext y; by_cases y = x <;> simp [*]

variable {Y Z : T → L} {x y : T} {a : L}

theorem set_swap (h : x ≠ y) (Y : T → L) (a b : L) :
    set (set Y x a) y b = set (set Y y b) x a := by
  funext t
  by_cases t = x
  · simp [*]
  by_cases t = y <;> simp [*, Ne.symm h]

variable [Preorder L]

theorem set_le (h : Y ≤ Z) (ha : a ≤ Z x) :
    set Y x a ≤ Z := by
  intro t
  by_cases e : t = x <;> simp [e, ha, h t]

theorem le_set (h : Y ≤ Z) (ha : Y x ≤ a) :
    Y ≤ set Z x a := by
  intro t
  by_cases e : t = x <;> simp [e, ha, h t]

theorem set_mono (h : Y ≤ Z) {b} (ha : a ≤ b) (x : T) :
    set Y x a ≤ set Z x b := by
  intro t
  by_cases e : t = x <;> simp [e, ha, h t]

end set

namespace Instrument.Good

variable {T L H : Type} [AddCommGroup T] [CompleteLattice L] [Ranked L]
  {I : Instrument T L H} (good : I.Good)
variable {h k : H} {x : T} {a : L} {Y Z : T → L}
include good

theorem gap_set (h) (Y) (x) (a) :
    I.mass h (set Y x (Y x ⊓ a)) =
      I.mass h Y - gap (I.read h Y x) a := by
  rw [good.mass_set _ _ _ _ inf_le_left, ← inf_assoc,
    inf_eq_left.mpr (good.read_le _ _ _)]
  unfold gap; ring

theorem read_eq (hh : Y ≤ Z) (hm : I.mass h Y = I.mass h Z) :
    I.read h Y = I.read h Z := by
  funext x
  apply le_antisymm (good.read_mono h hh x)
  rw [← gap_nonpos]
  have le := good.mass_mono h (set_mono hh
    (inf_le_inf (hh x) (le_rfl (a := I.read h Y x))) x)
  rw [good.gap_set, good.gap_set, gap_self, hm] at le
  exact (sub_le_sub_iff_left _).mp le

theorem charge (h Y Z) (s : Finset T) (hsub : ∀ x ∉ s, Y x ≤ Z x) :
    I.mass h Y ≤ I.mass h Z + ∑ x ∈ s, gap (I.read h Y x) (Z x) := by
  classical
  induction s using Finset.induction_on generalizing Y with
  | empty => simpa using good.mass_mono h (show Y ≤ Z from fun _ => hsub _ (by simp))
  | @insert x s hx ih =>
    have k (y) (hy : y ∉ s) : set Y x (Y x ⊓ Z x) y ≤ Z y := by
      by_cases e : y = x
      · simp [e]
      · simpa [e] using hsub y (by simp [e, hy])
    rw [Finset.sum_insert hx, add_left_comm, ← sub_le_iff_le_add', ← good.gap_set]
    apply (ih _ k).trans
    apply add_le_add le_rfl (Finset.sum_le_sum ?_)
    intro y _
    exact gap_mono_left (good.read_mono h (set_le le_rfl inf_le_left) y) _

theorem tighten (hZ : I.read h Y ≤ Z) (hle : Z ≤ Y) :
    I.mass h Z = I.mass h Y := by
  classical
  let := Ranked.metricSpace L
  let f (s : Finset T) (x : T) := if x ∈ s then Z x else Y x
  have ge (s : Finset T) : I.mass h Y ≤ I.mass h (f s) := by
    apply (good.charge h Y (f s) s (fun x hx => by simp [f, hx])).trans
    rw [Finset.sum_eq_zero, add_zero]
    intro x hx
    exact gap_eq_zero.mpr (by simpa [f, hx] using hZ x)
  have t : Tendsto f atTop (𝓝 Z) := by
    refine tendsto_pi_nhds.mpr fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ({x} : Finset T)] with s hx
    simp [f, hx (Finset.mem_singleton_self x)]
  refine le_antisymm (good.mass_mono h hle) (le_of_not_gt fun lt => ?_)
  obtain ⟨s, hs⟩ := (t.eventually (good.mass_usc h Z _ lt)).exists
  exact (ge s).not_gt hs

private theorem move (h : H) (Y : T → L) (x : T) (z : T) (a : L)
    (fin : {u | ¬ Y u ≤ a}.Finite)
    (hk : I.wt h + 2 ≤ I.wt k) :
    ∃ Z : T → L, {u | ¬ Z u ≤ a}.Finite ∧ I.read h Y x ≤ I.read k Z z := by
  let d := z - x
  let Z (u) := Y (u - d)
  obtain ⟨g, hg, eq⟩ := good.translate h d
  have m : I.mass g Z = I.mass h Y := by rw [eq]; simp [Z]
  refine ⟨Z, fin.preimage (f := fun u => u - d) (by
    intro i _ j _ e; exact sub_left_inj.mp e), ?_⟩
  apply le_trans _ (good.read_compare (h := g) (by rw [hg]; exact hk) Z z)
  rw [← gap_eq_zero]
  let b := I.read g Z z
  have e : (fun u => set Z z (Z z ⊓ b) (u + d)) = set Y x (Y x ⊓ b) := by
    have dx : x + d = z := by dsimp [d]; abel
    ext u
    by_cases w : u = x
    · simp [w, dx, Z, show z - d=x by rw [←dx, add_sub_cancel_right]]
    · have : u + d ≠ z := by rw [← dx]; simpa
      simp [this, w, Z]
  have r := eq (set Z z (Z z ⊓ b))
  rw [e, good.gap_set, good.gap_set, gap_self, m] at r
  exact sub_right_inj.mp r.symm

/-- Omission of finitely many points costs nothing as a test against a fixed cut.
Translate any violation to a point already satisfying the test for a
near-maximal constrained system; adjoining causes a rank gain. -/
theorem read_bound [Infinite T] (h : H) (Y) (a)
    (fin : {x | ¬ Y x ≤ a}.Finite) (x : T) : I.read h Y x ≤ a := by
  let k := I.center (I.wt h + 2)
  rw [← gap_nonpos]
  by_contra! bad
  let S := {r : ℝ | ∃ Z, {z | ¬ Z z ≤ a}.Finite ∧ r = I.mass k Z}
  have ne : S.Nonempty := ⟨_, Y, fin, rfl⟩
  have bd : BddAbove S :=
    ⟨I.mass k ⊤, by rintro _ ⟨_, -, rfl⟩; exact good.mass_mono k le_top⟩
  obtain ⟨_, ⟨Z, fZ, rfl⟩, gt⟩ := exists_lt_of_lt_csSup ne (sub_lt_self _ bad)
  obtain ⟨z, hz⟩ := fZ.exists_notMem
  simp at hz
  obtain ⟨U, fU, v⟩ := good.move h Y x z a fin (k := k) (good.wt_center _).ge
  let W := Z ⊔ U
  have fW : {z | ¬ W z ≤ a}.Finite := by
    simp only [W, Pi.sup_apply, sup_le_iff, not_and_or]
    exact fZ.union fU
  have e := good.mass_mono k (le_set (show Z ≤ W from le_sup_left)
    (x := z) (le_inf (show Z z ≤ W z from le_sup_left) hz))
  rw [good.gap_set] at e
  have vs := gap_mono_left (v.trans (good.read_mono k (show U ≤ W from le_sup_right) z)) a
  have b := le_csSup bd (show I.mass k W ∈ S from ⟨W, fW, rfl⟩)
  exact gt.not_ge (e.trans (sub_le_sub b vs))

theorem release [Infinite T] (h : H) {Y : T → L} {a : L}
    (hle : ∀ y, Y y ≤ a) (x : T) :
    I.mass h (set Y x ⊤) = I.mass h (set Y x a) := by
  let W := set Y x ⊤
  have f : {y | ¬ W y ≤ a}.Finite :=
    (Set.finite_singleton x).subset fun y hy => by
      by_contra n
      exact hy (by simpa [W, show y ≠ x from n] using hle y)
  have hy : I.read h W ≤ set Y x a := by
    intro y
    by_cases e : y = x
    · simpa [e] using good.read_bound h W a f y
    simpa [W, e] using good.read_le h W y
  exact (good.tighten hy (set_mono le_rfl le_top _)).symm

variable [CutOK L]

theorem increment (e : I.Step h k x) (Y) :
    I.mass k Y = I.mass h (set Y x ⊤) + rk (I.read k Y x) := by
  rw [← e.mass, good.mass_set _ _ _ _ bot_le]; simp

omit [CutOK L] in
theorem read_off (e : I.Step h k x) (Y) {y} (n : y ≠ x) :
    I.read k (set Y x ⊥) y = I.read h (set Y x ⊤) y := by
  have eq (a : L) := e.mass (set Y y (Y y ⊓ a))
  have v (a : L) :
      gap (I.read k (set Y x ⊥) y) a = gap (I.read h (set Y x ⊤) y) a := by
    apply sub_right_inj (a := I.mass k (set Y x ⊥)) |>.mp
    rw [←good.gap_set, e.mass, ←good.gap_set]
    simpa [set_swap n, n] using eq a
  apply le_antisymm
  · rw [← gap_eq_zero, v, gap_self]
  · rw [← gap_eq_zero, ← v, gap_self]

variable [Infinite T]

omit [Infinite T] in
theorem mass_up (e : I.Step h k x) (Y) :
    I.mass h Y ≤ I.mass k Y := by
  rw [good.increment e]
  exact (good.mass_mono h (le_set le_rfl le_top)).trans (le_add_of_nonneg_right (rk_nonneg _))

theorem mass_up_le (e : I.Step h k x)
    (hle : ∀ y, Y y ≤ a) :
    I.mass k Y ≤ I.mass h Y + rk a := by
  rw [good.increment e, good.release h hle]
  have t := good.mass_set h (set Y x a) x (Y x) (by simpa using hle x)
  rw [set_cancel, set_self] at t
  have q : I.read h (set Y x a) x ≤ a := by simpa using good.read_le h (set Y x a) x
  have le := gap_mono_left q (Y x)
  rw [gap, gap, inf_eq_right.mpr (hle x)] at le
  linarith [rk_mono (good.read_le k Y x)]

end Instrument.Good

end OAI.NumberTheory.Langlands.FundamentalCurve.Random
