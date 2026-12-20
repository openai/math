/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Book
public import OAI.NumberTheory.RankCircuits.Spectral.Words
public import OAI.NumberTheory.RankCircuits.NSA.IPredTelescope

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp

open EC Igneous Square NSA Growth IPred

variable {E : Env} {I J : Obj.{0}}

@[internal] def tileColor (E : Env) : ToneSpace E ⟶ᵢ Tile :=
  ★(Prod.fst)

@[internal] def word (a : Book E I) : Book E (IPred I) :=
  ★(Spectral.word a)

@[simp] theorem word_empty (a : Book E I) : word a emptyP = 1 := by
  standardize; exact Spectral.word_none a

theorem word_plus [f : HFinite I] (a : Book E I) (s : IPred I) (i : I) (hi : i ∉ s) :
    word a (plus i s) = a i * word a s := by standardize with f hi; exact Spectral.word_insert a s i hi

theorem ringing_word [f : HFinite I] (a : Book E I) (h : ∀ i, Ringing (a i)) (s : IPred I) :
    Ringing (word a s) := by
  standardize with f h
  let := Fintype.ofFinite I
  intro x
  rw [Spectral.word,finprod_eq_prod_of_fintype,Finset.prod_apply]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  split
  · exact h i x
  · exact one_ne_zero

private theorem prod_bound {K : Type} [Field K] [NumberField K] {A : Type}
    (u : A → K) (s : Finset A) : ht (∏ i ∈ s, u i) ≤ ∑ i ∈ s, ht (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ht_one]
  | insert _ _ hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact (ht_mul_le ..).trans (add_le_add le_rfl ih)

theorem Portable.cheap_word {a : Book E I} (h : Portable a) : CheapBook (word a) := by
  obtain ⟨t,ht,bd⟩ := h.bound
  intro s p
  have f := h.small.finite
  have : NF.weil (word a s p) ≤ hcard I * t := by
    standardize with bd f
    let := Fintype.ofFinite I
    rw [Spectral.word, finprod_eq_prod_of_fintype,Finset.prod_apply,Nat.card_eq_fintype_card]
    refine (prod_bound ..).trans ((Finset.sum_le_sum (g := fun _ => t) ?_).trans (by simp))
    intro i _
    split
    · exact bd _ _
    · rw [Pi.one_apply,ht_one]
      exact (ht_nonneg _).trans (bd i p)
  trop [h.small.mod]

/-- Headroom scale between query arities and the top. -/
@[trop_unfold] abbrev alto := ScaleSeq.QS 1250000

theorem ipred_small (h : alto.Small I) : heightS.Small (IPred I) := by
  have f := h.finite
  have g : (hcard (IPred I) : ℝˢ) ≤ hexp (hcard I) := by
    standardize with f
    classical
    let := Fintype.ofFinite I
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_fun,
      Fintype.card_prop, Nat.cast_pow,Nat.cast_ofNat]
    simpa [← Real.exp_nat_mul] using
      (pow_le_pow_left₀ (by norm_num) (show (2:ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1])
        (Fintype.card I))
  have b : hexp (hcard I) ≤ ScaleSeq.Cloud 649999990 := by
    have a : (hcard I : ℝˢ) ≤ ScaleSeq.Slack 649999990 := by trop only [h.mod]
    exact (show ∀ x y, x ≤ y → hexp x ≤ hexp y by
      standardize; exact fun _ _ => Real.exp_le_exp.mpr) _ _ a
  constructor
  · standardize with f; infer_instance
  · trop

theorem CheapBook.word {a : Book E I} (h : CheapBook a) (f : alto.Small I) :
    Portable (word a) :=
  ⟨ipred_small f, Portable.cheap_word ⟨f.mono (by trop), h⟩⟩

@[internal] def Pays (a : Book E I) (d : Book E J) :=
  let budget := overlay (word d) (patchBook (tileColor E))
  Buys (word a) budget budget

end OAI.NumberTheory.RankCircuits.Harp
