module

public import OAI.NumberTheory.RankCircuits.NSA.ShadowPart

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open NSA Growth
open scoped Topology


variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [EmbedStd K]

open EmbedStd (up)

/-- One-sided, no finiteness required. -/
@[trop_unfold] def Capped (x : K) (a : ℝ) := x ≤ₐ[2] up a

namespace Capped

variable {x y : K} {a b : ℝ}

lemma refl (a : ℝ) : Capped (up a : K) a := AlmostLE.refl _

lemma zero : Capped (0:K) 0 := by rw [Capped,EmbedStd.zero]; exact AlmostLE.refl _

lemma st (h : HasSt x a) : Capped x a := AlmostEq.le h

lemma mono (h : Capped x a) (k : a ≤ b) : Capped x b :=
  AlmostLE.trans h (.of_le ((EmbedStd.le ..).mpr k))

lemma down (h : Capped x a) (k : y ≤ₐ[2] x) : Capped y a := k.trans h

lemma add (h : Capped x a) (k : Capped y b) : Capped (x+y) (a+b) := by
  rw [Capped,EmbedStd.add]
  exact AlmostLE.add h k

lemma sum {ι : Type*} (s : Finset ι) {f : ι → K} {g : ι → ℝ}
    (h : ∀ i ∈ s, Capped (f i) (g i)) : Capped (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact add (h _ (Finset.mem_insert_self ..))
      (ih (fun _ hj => h _ (Finset.mem_insert_of_mem hj)))

lemma mul (h : Capped x a) (k : HasSt y b) (hy : 0 ≤ y) : Capped (y*x) (b*a) :=
  down (st (k.mul (.of_up _))) (AlmostLE.mul_left_nonneg h hy k.bdd)

lemma scale (h : Capped x a) (hb : 0 ≤ b) : Capped (up b*x) (b*a) :=
  h.mul (.of_up _) (EmbedStd.zero (K:=K) ▸ EmbedStd.mono.monotone hb)

lemma div (h : Capped x a) (hb : 0 ≤ b) : Capped (x/up b) (a/b) := by
  rw [div_eq_inv_mul,div_eq_inv_mul,← EmbedStd.inv]
  exact h.scale (inv_nonneg.mpr hb)

lemma back (h : Capped x a) (k : HasSt x b) : b ≤ a := (k.le (.of_up _)).mpr h

lemma nonneg (h : Capped (0:K) a) : 0 ≤ a := h.back .zero
