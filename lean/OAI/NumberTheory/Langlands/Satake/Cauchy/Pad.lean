module

public import OAI.NumberTheory.Langlands.Satake.Cauchy

/-!
# Adjacent ranks

The same Cauchy identity with unequal ranks by one, via padding the
smaller recurrence by a zero root.
-/

@[expose] public section

noncomputable section

open Finset

namespace OAI.NumberTheory.Langlands.Satake.Cauchy

open Extensions

variable {m : ℕ} {A B : Multiset ℂ} {f : Vec (m+1) → ℂ} {g : Vec m → ℂ}

/-- Pad a function by zero away from the smaller rank. -/
def pad (g : Vec m → ℂ) (x : Vec (m+1)) : ℂ :=
  if x (Fin.last m) = 0 then g (Fin.init x) else 0

lemma Part.init {x : Vec (m+1)} (hx : Part x) : Part (Fin.init x) :=
  ⟨fun _ => hx.1 _, fun _ _ h => hx.2 h⟩

lemma part_snoc {x : Vec m} (hx : Part x) : Part (Fin.snoc x 0) := by
  constructor
  · intro i
    cases i using Fin.lastCases <;> simp
    exact hx.1 _
  · intro i j h
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp_all
    · exact hx.1 _
    · exact hx.2 h

lemma Series.recur_all (hg : Series B g) {x} (hx : Part x) (r : ℕ) :
    up r g x = B.esymm r * g x := by
  by_cases hr : r ≤ m
  · exact hg.recur _ hx r hr
  · rw [Multiset.esymm_of_card_lt _ (by rw [hg.card]; omega), zero_mul]
    simp [up, powersetCard_eq_empty.mpr (show (univ : Finset (Fin m)).card < r by
      simpa using lt_of_not_ge hr)]

lemma Series.pad_series (hg : Series B g) : Series (0 ::ₘ B) (pad g) where
  card := by simp [hg.card]
  supp x hx := by
    rw [pad]
    split
    · rename_i h
      refine hg.supp _ fun hp => hx ?_
      simpa only [← h, Fin.snoc_init_self] using part_snoc hp
    · rfl
  recur x hx r _ := by
    have hn := hx.1 (Fin.last m)
    change 0 ≤ x (Fin.last m) at hn
    rw [up, pad]
    split
    · rename_i hzero
      have he : (0 ::ₘ B).esymm r = B.esymm r := by
        cases r <;> simp [Multiset.esymm_cons_succ]
      rw [he, ← hg.recur_all hx.init r, up]
      let e := Fin.castSuccEmb (n:=m)
      have hs : powersetCard r (univ.map e) ⊆ powersetCard r univ := by
        intro J hJ
        exact mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp hJ).2⟩
      rw [← sum_subset hs, powersetCard_map, sum_map]
      · refine sum_congr rfl fun J _ => ?_
        change pad g (x + inc (J.map e)) = _
        rw [pad, ite_eq_left (by simp [hzero,inc,e])]
        refine congrArg g (funext fun i => ?_)
        simp [Fin.init, inc, e]
      · intro J hJ hnot
        have hj : Fin.last m ∈ J := by
          by_contra hne
          refine hnot (mem_powersetCard.mpr ⟨?_,(mem_powersetCard.mp hJ).2⟩)
          intro i hi
          cases i using Fin.lastCases
          · contradiction
          · exact mem_map.mpr ⟨_,mem_univ _,rfl⟩
        simp [pad,inc,hzero,hj]
    · rw [mul_zero]
      refine sum_eq_zero fun J _ => ?_
      have hj : 0 ≤ inc J (Fin.last m) := inc_nn J _
      rw [pad, ite_eq_right (by rw [Pi.add_apply]; omega)]

theorem cauchy_adj (hf : Series A f) (hg : Series B g) {z} (hz : z ≠ 0)
    (hs : Small A B z) :
    HasSum (fun x => f (Fin.snoc x 0) * g x * z ^ wt x)
      (f 0 * g 0 / factor (A.tensor B) z) := by
  have hs' : Small A (0 ::ₘ B) z := by
    intro a ha b hb
    rcases Multiset.mem_cons.mp hb with rfl|hb
    · simp
    · exact hs a ha b hb
  have h := cauchy hf hg.pad_series hz hs'
  have he : factor A (0*z) = 1 := by
    simp [factor]
  rw [factor_tensor_cons, he, one_mul, show pad g 0 = g 0 from ite_eq_left rfl] at h
  let e : Vec m → Vec (m+1) := fun x => Fin.snoc x 0
  have hi : Function.Injective e := fun x y h => by
    simpa [e] using congrArg Fin.init h
  rw [← hi.hasSum_iff] at h
  · refine h.congr_fun fun x => ?_
    simp [e, wt, pad, Fin.sum_univ_castSucc]
  · intro x hx
    have hne : x (Fin.last m) ≠ 0 :=
      fun h => hx ⟨Fin.init x, by simp only [e, ← h, Fin.snoc_init_self]⟩
    simp [pad, hne]

end OAI.NumberTheory.Langlands.Satake.Cauchy
