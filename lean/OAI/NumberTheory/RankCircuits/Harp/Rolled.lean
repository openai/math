/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.PatternMix
public import OAI.NumberTheory.RankCircuits.Harp.Arity
public import OAI.NumberTheory.RankCircuits.Harp.Bindery
public import OAI.NumberTheory.RankCircuits.Spectral.Sale

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Arc

open NSA Growth ScaleSeq EC Igneous

open Pattern Square
variable {E : Env} {A I : Obj.{0}}

@[internal] def frac (u : Line E) (t : ℕˢ) :=
  (u + Pattern.cast E t)⁻¹

abbrev Listeners (A : Obj.{0}) := UnionObj (fixed Unit) A

instance : Nonempty (Listeners A) := ⟨UnionObj.left (std ())⟩

@[internal] def rolled (a : Book E A) (t : A ⟶ᵢ ℕˢ) : Book E (Listeners A) :=
  ★(Spectral.Sale.rolled a t)

@[simp] theorem first (a : Book E A) (t b) : rolled a t (UnionObj.left b) = 1 := by
  standardize; rfl

@[simp] theorem later (a : Book E A) (t i) :
    rolled a t (UnionObj.right i) = frac (a i) (t i) := by
  standardize; simp [Spectral.Sale.rolled]

theorem cheap (a : Book E A) (t : A ⟶ᵢ ℕˢ)
    (soft : CheapBook a) (m : ∀ i, heightS.Mod (t i)) :
    CheapBook (rolled a t) := by
  intro i
  rcases UnionObj.cases i with ⟨b,rfl⟩|⟨i,rfl⟩
  · rw [first]; exact soft_one
  · rw [later]; exact ((soft i).add (soft_cast _ (m i))).inv

abbrev FormVars (I : Obj.{0}) (n : ℕˢ) := I ×ᵢ HFin n

@[internal] def keys (n : ℕˢ) (k : I ⟶ᵢ ℕˢ) (d : Book E I) :
    Book E (FormVars I n) :=
  ★(Spectral.Sale.keys n k d)

@[internal] def share (a b : ℕˢ) : ℕˢ := ★(Spectral.Bank.share a b)

lemma keys_eq (n : ℕˢ) (k : I ⟶ᵢ ℕˢ) (d : Book E I) (q) :
    keys n k d q = d (ifst q) ^ share (k (ifst q)) (hval (isnd q)) := by
  standardize; rfl

lemma share_le (a b) : share a b ≤ a := by
  standardize; unfold Spectral.Bank.share; omega

lemma share_cast_le (a b) : (share a b : ℝˢ) ≤ a := by
  have h := share_le a b; standardize with h; exact_mod_cast h

lemma share_sum {a n : ℕˢ} (h : a < 2 ^ n) :
    hsum (fun i : HFin n => (share a (hval i) : ℝˢ)) = a := by
  standardize with h
  norm_num at h
  rw [FMeasure.eval_count]
  convert (show ∑ i : Fin n, (Spectral.Bank.share a i.val : ℝ) = a by
    rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range,
      Spectral.Bank.sum_share, min_eq_left (by omega)]) using 2
  exact Finset.ext fun _ => by simp

@[internal] def window (y : Book E I) :=
  score (tileColor E) (oneBook 1) y IPred.fullP

private lemma buys [fa : HFinite A] [fi : HFinite I] {k : I ⟶ᵢ ℕˢ}
    {a : Book E A} {d : Book E I} {t : A ⟶ᵢ ℕˢ}
    (pay : Pays a (repeatBy k d)) (good : ∀ i, Ringing (a i + Pattern.cast E (t i)))
    {n : ℕˢ} (lt : ∀ i, k i < 2 ^ n) :
    Buys (rolled a t) (window (keys n k d)) (window (keys n k d)) := by
  standardize with fa fi pay good lt
  let := Fintype.ofFinite A
  let := Fintype.ofFinite I
  exact Spectral.Sale.sale pay good lt

abbrev ArcInk (E : Env) (I : Obj.{0}) := Ink E I (fixed Unit)

@[internal] def utter (x : Book E I) (e : ArcInk E I) := blend (window x) e

lemma package {u : Book E A} {x : Book E I}
    (pa : Buys u (window x) (window x))
    (pu : Portable u) (cx : CheapBook x) (sm : alto.Small I) :
    ∃ v : Line E, Ringing v ∧ Soft v ∧
      ∃ c : A ⟶ᵢ ArcInk E I, (∀ i, SoftInk (c i)) ∧
        ∀ i, utter x (c i) = v * u i := by
  have px : Portable (window x) :=
    portable_score _ _ (portable_oneBook soft_one) sm cx
  obtain ⟨v,h,w,r⟩ := pa.fund pu px px
  have := px.small.finite
  let out : Book E A := ★(fun i => v * u i)
  have eq (i) : out i = v * u i := by unfold out; standardize; rfl
  obtain ⟨c,g,hc⟩ := written_family out (window x) (fun i => by rw [eq]; exact r i)
  exact ⟨v,h,w.soft px,c,g, fun i => (hc i).trans (eq i)⟩

lemma keys_cheap {k : I ⟶ᵢ ℕˢ} {d : Book E I}
    (mk : ∀ i, alto.Mod (k i)) (cheap : CheapBook d) (n : ℕˢ) :
    CheapBook (keys n k d) := by
  intro q
  rw [keys_eq]
  exact (cheap _).pow (by trop [mk (ifst q), share_cast_le (k (ifst q)) (hval (isnd q))])

/-- Shifted reciprocals with a common denominator:
denominator and numerators written in the compressed word system
with soft coefficients. -/
theorem sale {k : I ⟶ᵢ ℕˢ}
    {a : Book E A} {d : Book E I} {t : A ⟶ᵢ ℕˢ}
    (pay : Pays a (repeatBy k d))
    (pa : Portable a)
    (cheapD : CheapBook d)
    (sm : alto.Small I)
    (mk : ∀ i, alto.Mod (k i))
    (good : ∀ i, Ringing (a i + Pattern.cast E (t i)))
    (size : ∀ i, heightS.Mod (t i))
    {n : ℕˢ} (lt : ∀ i, k i < 2 ^ n) (mn : alto.Mod n) :
    ∃ v : Line E, Ringing v ∧ Soft v ∧
      ∃ c : Listeners A ⟶ᵢ ArcInk E (FormVars I n),
        (∀ i, SoftInk (c i)) ∧
        ∀ i, utter (keys n k d) (c i) = v * rolled a t i := by
  have sa := pa.small
  have := sa.finite
  have := sm.finite
  have := Scale.small_hFin mn
  exact package (buys pay good lt)
    ⟨inferInstance,cheap _ _ pa.cheap size⟩
    (keys_cheap mk cheapD n) inferInstance

end OAI.NumberTheory.RankCircuits.Harp.Arc
