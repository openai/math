module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Approx

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

/-! Congruence conditions.

* `Away t J`: divisor supported away from a set.
* `Near F x`: close to 1 at the positive support `F.bad` of the modulus.
* `Tight t J x`: at a set of places, prescribed valuation.
-/

section
variable {K : Type} [Field K]
variable {t u : Finset (V K)} {I J F G : D K}

def Away (t : Finset (V K)) (J : D K) : Prop := ∀ v ∈ t, J v = 0

namespace Away

lemma zero (t : Finset (V K)) : Away t 0 := fun _ _ ↦ rfl
lemma empty (I : D K) : Away ∅ I := by simp [Away]

lemma mono (h : Away t I) (s : u ⊆ t) : Away u I := fun v hv ↦ h v (s hv)
lemma notMem (h : Away t I) {v : V K} (hv : v ∈ I.support) : v ∉ t :=
  fun h' ↦ Finsupp.mem_support_iff.mp hv (h v h')

lemma add (h : Away t I) (h' : Away t J) : Away t (I+J) :=
  fun _ hv ↦ by simp [h _ hv,h' _ hv]
lemma neg (h : Away t I) : Away t (-I) := fun _ hv ↦ by simp [h _ hv]
lemma sub (h : Away t I) (h' : Away t J) : Away t (I-J) :=
  fun _ hv ↦ by simp [h _ hv,h' _ hv]

lemma union (h : Away t I) (h' : Away u I) : Away (t ∪ u) I :=
  fun v hv ↦ (Finset.mem_union.mp hv).elim (h v) (h' v)
lemma atom {v : V K} (h : v ∉ t) : Away t v.atom :=
  fun w hw ↦ by rw [V.atom_apply, ite_eq_right]; rintro rfl; contradiction

end Away

def awayGroup (t : Finset (V K)) : AddSubgroup (D K) where
  carrier := {I | Away t I}
  zero_mem' := Away.zero t
  add_mem' := Away.add
  neg_mem' := Away.neg

def cut (t : Finset (V K)) : D K →+ D K where
  toFun I := I.fill t fun _ ↦ 0
  map_zero' := by ext; simp [D.fill_apply]
  map_add' _ _ := by ext; simp [D.fill_apply]; split <;> simp

lemma cut_apply (t : Finset (V K)) (I : D K) (v : V K) :
    cut t I v = if v ∈ t then 0 else I v := rfl

lemma away_cut (t : Finset (V K)) (I : D K) : Away t (cut t I) :=
  fun _ hv ↦ by simp [cut_apply,hv]

lemma Away.cut_eq (h : Away t I) : cut t I = I := by
  ext v; rw [cut_apply]; split
  · exact (h v ‹_›).symm
  rfl

def toAway (t : Finset (V K)) : D K →+ awayGroup t :=
  (cut t).codRestrict _ (away_cut t)

lemma toAway_val (t : Finset (V K)) (I : D K) : (toAway t I).val = cut t I := rfl

namespace D

def bad (F : D K) : Finset (V K) := F.support.filter fun v ↦ 0 < F v

@[simp] lemma mem_bad {v : V K} : v ∈ F.bad ↔ 0 < F v := by
  simp only [bad,Finset.mem_filter,Finsupp.mem_support_iff,and_iff_right_iff_imp]
  exact fun h ↦ h.ne'

lemma bad_mono (h : F ≤ G) : F.bad ⊆ G.bad :=
  fun v hv ↦ mem_bad.mpr ((mem_bad.mp hv).trans_le (h v))

@[simp] lemma bad_zero : (0 : D K).bad = ∅ := by simp [bad]

lemma zero_off (h : 0 ≤ F) {v : V K} (hv : v ∉ F.bad) : F v = 0 :=
  le_antisymm (not_lt.mp (mt mem_bad.mpr hv)) (h v)

lemma bad_add (h : 0 ≤ F) (h' : 0 ≤ G) : bad (F+G) = F.bad ∪ G.bad := by
  ext v
  simp
  have : 0 ≤ F v := h v
  have : 0 ≤ G v := h' v
  omega

end D

/-- Modulus of depth `n+1` everywhere on a set. -/
def deep (t : Finset (V K)) (n : ℕ) : D K := D.fill 0 t (fun _ ↦ n+1)

lemma deep_apply (t : Finset (V K)) (n : ℕ) (v : V K) :
    deep t n v = if v ∈ t then (n : ℤ)+1 else 0 := rfl

lemma deep_nn (t : Finset (V K)) (n : ℕ) : 0 ≤ deep t n :=
  fun v ↦ by simp only [Finsupp.coe_zero, Pi.zero_apply, deep_apply]; split <;> omega

@[simp] lemma deep_bad (t : Finset (V K)) (n : ℕ) : (deep t n).bad = t := by
  ext v; by_cases h : v ∈ t <;> simp [deep_apply,h]

lemma deep_mono {m n : ℕ} (h : t ⊆ u) (le : m ≤ n) : deep t m ≤ deep u n := by
  intro v; rw [deep_apply]
  split
  · simp [deep_apply,h ‹_›,le]
  exact deep_nn _ _ v

lemma le_deep (h : F.bad ⊆ t) : ∃ n, F ≤ deep t n := by
  refine ⟨t.sup (fun v ↦ (F v).toNat), fun v ↦ ?_⟩
  rw [deep_apply]
  split
  · have := Finset.le_sup (f := fun w ↦ (F w).toNat) (show v ∈ t by assumption)
    omega
  · exact not_lt.mp (fun hv ↦ ‹v ∉ t› (h (D.mem_bad.mpr hv)))

variable [NumberField K] {x y : K}

def Tight (t : Finset (V K)) (J : D K) (x : K) : Prop :=
  ∀ v ∈ t, v.At (J v) x

namespace Tight

lemma mono (h : Tight t J x) (s : u ⊆ t) : Tight u J x := fun v hv ↦ h v (s hv)

lemma mul (hx : Tight t I x) (hy : Tight t J y) : Tight t (I+J) (x*y) :=
  fun v hv ↦ (hx v hv).mul (hy v hv)

lemma away (h : Tight t J x) : Away t (divisor x - J) :=
  fun v hv ↦ sub_eq_zero.mpr (h v hv).2

lemma of_away (hx : x ≠ 0) (h : Away t (divisor x - J)) : Tight t J x :=
  fun v hv ↦ ⟨hx, sub_eq_zero.mp (h v hv)⟩

lemma close (hx : Tight F.bad J x)
    (h : ∀ v ∈ F.bad, v.Halo (J v + F v) (y-x)) : Tight F.bad J y :=
  fun v hv ↦ (hx v hv).close (h v hv) (lt_add_of_pos_right _ (D.mem_bad.mp hv))

/-- Cancellation of a locally-generating factor in a congruence. -/
lemma cancel (hx : Tight F.bad I x) (hy : y ∈ J.lat)
    (h : x * y ∈ D.lat (I+J+F)) : y ∈ D.lat (J+F) := by
  apply V.lat.mpr
  intro v
  rw [Finsupp.add_apply]
  by_cases hv : v ∈ F.bad
  · have := (V.lat.mp h v).div (hx v hv)
    rwa [Finsupp.add_apply,Finsupp.add_apply,
      mul_div_cancel_left₀ _ (hx v hv).1, add_assoc, add_sub_cancel_left] at this
  exact (V.lat.mp hy v).mono (add_le_of_nonpos_right (not_lt.mp (mt D.mem_bad.mpr hv)))

end Tight

def Near (F : D K) (x : K) : Prop :=
  ∀ v ∈ F.bad, v.Halo (F v) (x-1)

namespace Near

lemma one (F : D K) : Near F 1 := fun _ _ ↦ by simp
lemma empty (x : K) : Near 0 x := by simp [Near]

lemma mono (h : Near F x) (s : G ≤ F) : Near G x :=
  fun v hv ↦ (h v (D.bad_mono s hv)).mono (s v)

lemma tight (h : Near F x) : Tight F.bad 0 x :=
  fun v hv ↦ v.one_at.close (h v hv) (D.mem_bad.mp hv)

lemma away (h : Near F x) : Away F.bad (divisor x) :=
  fun v hv ↦ (h.tight v hv).2

lemma close (hx : Near F x) (h : ∀ v ∈ F.bad, v.Halo (F v) (y-x)) : Near F y :=
  fun v hv ↦ by simpa using (h v hv).add (hx v hv)

lemma mul (hx : Near F x) (hy : Near F y) : Near F (x*y) := by
  refine hx.close fun v hv ↦ ?_
  simpa [mul_sub] using (hx.tight v hv).halo.mul (hy v hv)

end Near

lemma Tight.near_div (hx : Tight F.bad J x)
    (h : ∀ v ∈ F.bad, v.Halo (J v + F v) (y-x)) : Near F (y/x) := by
  intro v hv
  have := (h v hv).div (hx v hv)
  rwa [sub_div, div_self (hx v hv).1, add_sub_cancel_left] at this

lemma Near.div (hx : Near F x) (hy : Near F y) : Near F (x/y) :=
  hy.tight.near_div (fun v hv ↦ by simpa using (hx v hv).sub (hy v hv))

lemma Near.inv (hx : Near F x) : Near F x⁻¹ := by
  simpa using (Near.one F).div hx

def tube (F : D K) : Subgroup Kˣ where
  carrier := {x | Near F x}
  one_mem' := Near.one _
  mul_mem' := Near.mul
  inv_mem' {x} hx := by
    change Near _ _
    simpa using (Near.inv (x := (x : K)) hx)

lemma Near.zpow (hx : Near F x) (n : ℤ) : Near F (x^n) := by
  by_cases h : x = 0
  · rintro v hv; exact ((hx.tight v hv).1 h).elim
  have h := (tube F).zpow_mem (show Units.mk0 x h ∈ tube F from hx) n
  simpa [tube] using h

lemma approximate_tight {a : V K → K}
    (h : ∀ v ∈ t, v.At (J v) (a v)) (m : V K → ℤ) :
    ∃ x : Kˣ, Tight t J x ∧ J ≤ divisor (x : K) ∧
      ∀ v ∈ t, v.Halo (m v) ((x : K)-a v) := by
  obtain ⟨x,hx,out⟩ := approximate J t a (fun v ↦ max (J v + 1) (m v))
  have tight : Tight t J x := fun v hv ↦ (h v hv).close (hx v hv) (by omega)
  refine ⟨x, tight, fun v ↦ ?_, fun v hv ↦ (hx v hv).mono (le_max_right ..)⟩
  by_cases hv : v ∈ t
  · exact (tight v hv).2.ge
  exact out v hv

lemma Away.move (h : Away F.bad J) (t : Finset (V K)) :
    ∃ x : Kˣ, Near F x ∧ Away t (J + divisor (x : K)) ∧ 0 ≤ J + divisor (x : K) := by
  choose a ha using fun v : V K ↦ v.exists_at (-J v)
  have hat : ∀ v ∈ F.bad ∪ t, v.At ((-J) v) (if v ∈ F.bad then 1 else a v) := by
    intro v _
    split
    · rw [Finsupp.neg_apply,h v ‹_›,neg_zero]
      exact v.one_at
    · exact ha v
  obtain ⟨x,tight,le,close⟩ := approximate_tight hat F
  refine ⟨x,fun v hv ↦ ?_,fun v hv ↦ ?_,neg_le_iff_add_nonneg'.mp le⟩
  · simpa only [ite_eq_left hv] using close v (Finset.mem_union_left _ hv)
  · rw [Finsupp.add_apply,(tight v (Finset.mem_union_right _ hv)).2]
    simp

end
