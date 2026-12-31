module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Movement
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

open Filter Supply Cube
open scoped Ac

variable {I : Type} {s : Station I} {M : Machine I} {p : Lamps M} {n : ℕ}


/-- Edge induction inside an interval. -/
theorem roll {a z : Vtx n} {P : Vtx n → Prop} (base : P a)
    (step : ∀ {b c}, a ≤ b → Edge b c → c ≤ z → P b → P c) :
    ∀ t, a ≤ t → t ≤ z → P t := by
  have aux (k : ℕ) : ∀ t, level t = k → a ≤ t → t ≤ z → P t := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro t et at' tz
      by_cases e : a = t
      · exact e ▸ base
      obtain ⟨j, hj⟩ : ∃ j, a j ≠ t j := not_forall.mp (fun h => e (funext h))
      obtain ⟨aj, tj⟩ : a j = false ∧ t j = true := by
        revert hj
        have : a j ≤ t j := at' j
        revert this
        cases a j <;> cases t j <;> decide
      let b := Function.update t j false
      have w : Step b t j :=
        ⟨Function.update_self .., tj, fun k h => Function.update_of_ne h ..⟩
      have ab : a ≤ b := by
        intro k
        by_cases h : k = j
        · simp [h, aj, w.src]
        rw [w.same k h]
        exact at' k
      apply step ab w.edge tz
      apply ih _ _ _ rfl ab (w.edge.le.trans tz)
      rw [← et, w.edge.level]
      exact Nat.lt_succ_self _
  exact fun t => aux _ t rfl

lemma chain {z : Vtx n} {P : Vtx n → Prop} (base : P ⊥)
    (step : ∀ {b c}, Edge b c → P b → P c) : P z :=
  roll (z := z) base (fun _ h _ => step h) _ bot_le le_rfl

variable {i : I}

lemma patch_fill (Y : Fin n → I → Tokens) {a b : Vtx n} (e : Edge a b) :
    fill Y a i ∪ Y e.step.choose i = fill Y b i := by
  let j := e.step.choose
  have w : Step a b j := e.step.choose_spec
  ext x
  simp only [fill, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨k, hk, hx⟩ | hx)
    · exact ⟨k, top_unique ((le_of_eq hk.symm).trans (e.le k)), hx⟩
    · exact ⟨j, w.tgt, hx⟩
  · rintro ⟨k,hk,hx⟩
    by_cases h : k = j
    · subst k; exact Or.inr hx
    · exact Or.inl ⟨k, (w.same k h).trans hk, hx⟩

/-- Source and target degrees identify the patching. -/
lemma patch_words {A : Vtx n → Tokens} {Y : Fin n → I → Tokens}
    (w : ∀ a b (e : Edge a b), deg (A a) + deg (Y e.step.choose i) = deg (A b))
    (a) : CatWords (A ⊥) (fill Y a i) (A a) := by
  apply chain (P := fun a => CatWords (A ⊥) (fill Y a i) (A a))
  · have b : (⊥ : Vtx n) = fun _ => false := rfl
    apply deg_cat
    simp [fill, b]
  · intro b c e h
    rw [← patch_fill Y e]
    apply deg_cat
    have ep := deg_cat (w b c e)
    rw [deg_union (ep.disj.mono_left h.right), ← add_assoc, h.add, ep.add]

variable {x : Qty} {m : I → Marker} {rgo : Range I}

def Peg (s : Station I) (A : I → Tokens) (m : I → Marker) :=
  ∀ᶠ i in s.U.f, (s.K i).Marked (A i) (m i)

lemma fill_fits {A Y B : I → Tokens} (cat : ∀ᶠ i in s.U.f, CatWords (A i) (Y i) (B i))
    (ha : Peg s A m) (hb : Peg s B m) : Fits s A m Y := by
  refine ⟨cat.mono fun i h => h.disj, ?_⟩
  filter_upwards [cat, ha, hb] with i hc hk hm
  refine hm.before.mono ?_ (Finset.Subset.refl _)
  intro t ht
  exact Finset.mem_sdiff.mpr ⟨hc.right ht, fun h => Finset.disjoint_left.mp hc.disj (hk.1 h) ht⟩

variable {E : Battery M}

def seamSigned (P Q : Plate p) {Y} (f : Op Y E) (i : I) (A B : Tokens) (r t : Slip M i) :=
  ((f.spin p i A B).push (P.signedWr i A r (E i))).defect (Q.signedWr i B t (E i))

lemma tiny_seam {P Q : Plate p} {A B Y} {f : Op Y E} {r t : ∀ i, Slip M i}
    (fee : SignedPay s rgo x P Q f)
    (ha : Mark s x A m) (ra : rgo A) (hb : Peg s B m)
    (hr : Auth s A r) (ht : Auth s B t)
    (w : ∀ᶠ i in s.U.f, deg (A i) + deg (Y i) = deg (B i)) :
    Small s p m (fun i => seamSigned P Q f i (A i) (B i) (r i) (t i)) := by
  have cat := w.mono fun i => deg_cat
  have hu : Auth s (fun i => A i ∪ Y i) t := by
    filter_upwards [ht, cat] with i ht hc
    rw [hc.eq]; exact ht
  have h : Small s p m (fun i => seamSigned P Q f i (A i) (A i ∪ Y i) (r i) (t i)) :=
    fee _ _ ha ra (fill_fits cat (ha.marked.mono fun i h => h.1) hb) _ _ hr hu
  apply Tendsto.congr' _ h
  filter_upwards [cat] with i hc
  rw [hc.eq]

lemma tiny_tooth {P Q : Vtx n → Plate p} {A : Vtx n → I → Tokens}
    {Y : Fin n → I → Tokens} {f : ∀ j, Op (Y j) E} {r : ∀ i, Vtx n → Slip M i}
    (Need : Vtx n → Prop) (ha : Peg s (A ⊥) m) (hb : Peg s (A ⊤) m)
    (hr : ∀ a, Need a → Auth s (A a) (fun i => r i a))
    (w : ∀ᶠ i in s.U.f, ∀ a b (e : Edge a b), deg (A a i) + deg (Y e.step.choose i) = deg (A b i))
    (k)
    (fee : Fits s (A ⊥) m (full Y) →
      (∀ a, Need a → Auth s (fun i => A ⊥ i ∪ fill Y a i) (fun i => r i a)) →
      Small s p m (fun i => toothSigned P Q f i (fun a => A ⊥ i ∪ fill Y a i) (r i) k)) :
    Small s p m (fun i => toothSigned P Q f i (fun a => A a i) (r i) k) := by
  have cat := w.mono fun i => patch_words (A := fun a => A a i)
  have hits := fill_fits (Y := fill Y ⊤) (cat.mono fun i h => h ⊤) ha hb
  have fullTop : fill Y ⊤ = full Y := by
    funext i
    simp [fill, full]
  rw [fullTop] at hits
  have hu a (h : Need a) : Auth s (fun i => A ⊥ i ∪ fill Y a i) (fun i => r i a) := by
    filter_upwards [hr a h, cat] with i hx hc
    rw [(hc a).eq]; exact hx
  apply Tendsto.congr' _ (fee hits hu)
  filter_upwards [cat] with i hc
  rw [show (fun a => A ⊥ i ∪ fill Y a i) = (fun a => A a i) from
    funext fun a => (hc a).eq]

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
