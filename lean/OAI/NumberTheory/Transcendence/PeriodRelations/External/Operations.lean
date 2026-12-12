module

public import OAI.NumberTheory.Transcendence.PeriodRelations.External.Specifications
public import OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Iteration

/-!
# PT operations on tokens

* `solver_apply` to use a solver internally.
* Arrays: `array_intro` (pt rule), `array_read`, `array_collect`.
* Lists and bags: e.g., `many_decode` and `many_decode'`. Obtain internal
  representation of a list, using elementwise decoder (optionally
  with extra proof).
-/

public section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.External

open Polytime
universe u

lemma solver_apply (s : Solver) :
    CanPT (ALLP (a b : Token) (_ : s.does a b), a ⟶ₚ b) :=
  ⟨fun r => ULift.up (s.run (ULift.down r)), fun _ _ _ h => Quick.comp s.quick h,
    fun _ _ h r hr => h (ULift.down r) hr⟩

@[pt_rule] lemma array_intro :
    CanPT (INPUTP n : ℕ, ALLP ts : Fin n → Token,
      (INPUTP i, ts i) ⟶ₚ array ts) := by
  pt_intro n ts h
  unfold array many
  pt_apply tabListPT
  · rw [List.length_ofFn]
    pt
  · pt_intro i hi
    rw [List.getElem_ofFn]
    pt_apply h
    pt_change Get i
    pt

lemma array_as_many {n : ℕ} (ts : Fin n → Token) :
    array ts = many (List.ofFn ts) := rfl

lemma many_as_array (ts : List Token) :
    many ts = array ts.get := by simp [array]

lemma many_map {α : Type*} (f : α → Token) (xs : List α) :
    many (xs.map f) = array (fun i => f (xs.get i)) := by
  change _ = array (f ∘ xs.get)
  rw [array, ← List.map_ofFn (g := f), List.ofFn_get]

lemma getList_array {α : Type*} [PRep α] (xs : List α) :
    Get xs = array (fun i => Get (xs.get i)) :=
  many_map _ _

/-- Direct semantics of pack. -/
lemma many_spec (ts : List Token) (w : PWord) :
    (many ts).accepts w ↔
      w.len = ts.length ∧ ∀ (i : ℕ) (hi : i < ts.length),
        ts[i].accepts (PWord.right^[i] w).left := by
  refine ⟨fun h => ⟨packList_len h, packList_entry h⟩, ?_⟩
  induction ts generalizing w with
  | nil =>
    rintro ⟨h, -⟩
    cases w with
    | nil => exact rfl
    | pair => simp [PWord.len] at h
  | cons t ts ih =>
    rintro ⟨h, h'⟩
    cases w with
    | nil => simp [PWord.len] at h
    | pair a b =>
      refine ⟨a, b, h' 0 (by simp), ih b ⟨by simpa [PWord.len] using h, ?_⟩, rfl⟩
      intro i hi
      exact h' (i+1) (by simpa)

lemma array_spec {n : ℕ} (ts : Fin n → Token) (w : PWord) :
    (array ts).accepts w ↔
      w.len = n ∧ ∀ i, (ts i).accepts (PWord.right^[i.val] w).left := by
  simp [array, many_spec, Fin.forall_iff]

lemma array_read :
    CanPT (ALLP (n : ℕ) (ts : Fin n → Token),
      array ts ⟶ₚ Get n ∧ₚ INPUTP i, ts i) := by
  pt_intro n ts _
  pt_obtain w hw := asWord (array ts)
  · pt
  rw [array_spec] at hw
  pt_split
  · pt_via w.len
    · pt
    · exact hw.1
  · pt_intro i
    pt_apply ofWord _ _ (hw.2 i)
    pt_have : Get i.val
    · pt_change Get i
      pt
    pt

lemma token_ext (t u : Token) (h : ∀ w, t.accepts w ↔ u.accepts w) : t = u := by
  obtain ⟨p⟩ := t
  obtain ⟨q⟩ := u
  congr
  funext r
  exact propext (h (ULift.down r))

lemma array_some {n : ℕ} {α : Fin n → Sort*} (t : ∀ i, α i → Token) :
    (array fun i => SOMEP x, t i x) = SOMEP (x : ∀ i, α i), array (fun i => t i (x i)) := by
  apply token_ext
  intro w
  rw [array_spec]
  change (_ ∧ ∀ i : Fin n, ∃ x, (t i x).accepts (PWord.right^[i.val] w).left) ↔
    ∃ x : ∀ i, α i, (array fun i => t i (x i)).accepts w
  simp_rw [array_spec]
  exact (and_congr Iff.rfl Classical.skolem).trans exists_and_left.symm

lemma array_ensure {n : ℕ} (p : Fin n → Prop) (t : Fin n → Token) :
    (array fun i => Ensure (p i) (t i)) = Ensure (∀ i, p i) (array t) := by
  apply token_ext
  intro w
  rw [array_spec]
  change _ ↔ _ ∧ (array t).accepts w
  rw [array_spec]
  exact ⟨fun ⟨h, g⟩ => ⟨fun i => (g i).1, h, fun i => (g i).2⟩,
    fun ⟨p, h, g⟩ => ⟨h, fun i => ⟨p i, g i⟩⟩⟩

lemma array_collect :
    CanPT (INPUTP n : ℕ, ALLP (α : Fin n → Sort u) (t : ∀ i, α i → Token),
      (INPUTP i, SOMEP x, t i x) ⟶ₚ SOMEP (x : ∀ i, α i), array (fun i => t i (x i))) := by
  pt_intro n α t _
  rw [← array_some]
  pt

lemma array_collect' :
    CanPT (INPUTP n : ℕ, ALLP (α : Fin n → Sort u) (t : ∀ i, α i → Token)
        (p : ∀ i, α i → Prop),
      (INPUTP i, SOMEP x, Ensure (p i x) (t i x)) ⟶ₚ
        SOMEP (x : ∀ i, α i), Ensure (∀ i, p i (x i)) (array (fun i => t i (x i)))) := by
  pt_intro n α t p halg
  simp_rw [← array_ensure]
  pt_apply array_collect n α (fun i x => Ensure (p i x) (t i x))
  · pt
  · pt_apply halg pt_stop

/-- Input and output tokens on the same list. -/
lemma many_lift :
    CanPT (ALLP (α : Type u) (f g : α → Token) (xs : List α),
      many (xs.map f) ⟶ₚ (ALLP (x : α) (_ : x ∈ xs), f x ⟶ₚ g x) ⟶ₚ many (xs.map g)) := by
  pt_intro α f g xs hx h
  rw [many_map] at hx ⊢
  pt_have r := array_read _ (fun i => f (xs.get i))
  · pt_apply hx
  pt_apply array_intro
  · pt
  · pt_intro i
    pt_apply h _ (List.get_mem ..)
    pt_apply r pt_snd i
    pt

lemma many_decode :
    CanPT (ALLP (α : Type u) [PRep α] (f : α → Token) (xs : List α),
      many (xs.map f) ⟶ₚ (ALLP (x : α) (_ : x ∈ xs), f x ⟶ₚ Get x) ⟶ₚ Get xs) := by
  pt_intro α _ f xs
  pt_change (many (xs.map f) ⟶ₚ _ ⟶ₚ many (xs.map Get))
  pt_apply many_lift α f Get xs pt_stop

lemma many_encode :
    CanPT (ALLP (α : Type u) [PRep α] (f : α → Token) (xs : List α),
      Get xs ⟶ₚ (INPUTP x : α, ALLP _ : x ∈ xs, f x) ⟶ₚ many (xs.map f)) := by
  pt_intro α _ f xs hx h
  pt_apply many_lift α Get f xs
  · pt_change Get xs
    pt
  · pt_intro x hx' _
    pt_apply h x hx'
    pt

lemma many_map_ensure {α : Type*} (xs : List α) (p : α → Prop) (f : α → Token) :
    many (xs.map fun x => Ensure (p x) (f x)) =
      Ensure (∀ x ∈ xs, p x) (many (xs.map f)) := by
  rw [many_map, many_map, array_ensure]
  rw [show (∀ i, p (xs.get i)) = (∀ x ∈ xs, p x) from by simp [List.mem_iff_get]]

lemma many_decode' :
    CanPT (ALLP (α : Type u) [PRep α] (f : α → Token) (xs : List α) (p : α → Prop),
      many (xs.map f) ⟶ₚ (ALLP (x : α) (_ : x ∈ xs), f x ⟶ₚ Ensure (p x) (Get x)) ⟶ₚ
      Ensure (∀ x ∈ xs, p x) (Get xs)) := by
  pt_intro α _ f xs p hx halg
  pt_change Ensure _ (many (xs.map Get))
  rw [← many_map_ensure]
  pt_apply many_lift α f _ xs
  · pt_apply hx
  · pt_apply halg pt_stop

lemma bag_lift :
    CanPT (ALLP (α : Type u) (f g : α → Token) (s : Finset α),
      bag f s ⟶ₚ (ALLP (x : α) (_ : x ∈ s), f x ⟶ₚ g x) ⟶ₚ bag g s) := by
  pt_intro α f g s hb h
  pt_obtain xs hx (hlist) := hb
  pt_use xs
  pt_split
  · pt_apply many_lift α f g xs
    · pt_apply hlist
    · pt_intro x hx'
      pt_apply h x (by simpa [← Finset.mem_val, ← hx]) pt_stop
  · exact hx

lemma bag_decode :
    CanPT (ALLP (α : Type u) [PRep α] (f : α → Token) (s : Finset α),
      bag f s ⟶ₚ (ALLP (x : α) (_ : x ∈ s), f x ⟶ₚ Get x) ⟶ₚ Get s) := by
  pt_intro α _ f s
  pt_change (bag f s ⟶ₚ _ ⟶ₚ bag Get s)
  pt_apply bag_lift α f Get s pt_stop

lemma bag_decode' :
    CanPT (ALLP (α : Type u) [PRep α] (f : α → Token) (s : Finset α) (p : α → Prop),
      bag f s ⟶ₚ (ALLP (x : α) (_ : x ∈ s), f x ⟶ₚ Ensure (p x) (Get x)) ⟶ₚ
      Ensure (∀ x ∈ s, p x) (Get s)) := by
  pt_intro α _ f s p hb h
  pt_obtain xs hx (hlist) := hb
  have mem (x : α) : x ∈ s ↔ x ∈ xs := by simp [← Finset.mem_val, ← hx]
  pt_obtain hp := many_decode' α f xs p
  · pt_apply hlist
  · pt_intro x hx'
    pt_apply h x ((mem x).mpr hx') pt_stop
  pt_split
  · pt_change (FINDP l : List α, (l : Multiset α) = s.val)
    pt_use xs
    · pt
    · exact hx
  · simpa only [mem]

lemma bag_encode :
    CanPT (ALLP (α : Type u) [PRep α] (f : α → Token) (s : Finset α),
      Get s ⟶ₚ (INPUTP x : α, ALLP _ : x ∈ s, f x) ⟶ₚ bag f s) := by
  pt_intro α _ f s hx h
  pt_apply bag_lift α Get f s
  · pt_change Get s
    pt
  · pt_intro x hx' _
    pt_apply h x hx'
    pt

lemma array_lift :
    CanPT (ALLP (n : ℕ) (a b : Fin n → Token),
      array a ⟶ₚ (INPUTP i, a i ⟶ₚ b i) ⟶ₚ array b) := by
  pt_intro n a b _ h
  pt_have r := array_read n a
  · pt
  pt_apply array_intro
  · pt
  · pt_intro i
    pt_apply h i
    · pt
    · pt_apply r pt_snd i
      pt

lemma array_table :
    CanPT (ALLP (n : ℕ) (α : Fin n → Type u) [∀ i, PRep (α i)] (x : ∀ i, α i),
      (array fun i => Get (x i)) ⟶ₚ Get x) := by
  pt_intro n α _ x _
  pt_rep
  pt_use List.ofFn id
  pt_split
  · rw [List.map_ofFn]
    pt_rep
    rw [List.map_ofFn]
    pt_change (array fun i => Get (⟨i, x i⟩ : Sigma α))
    pt_apply array_lift n (fun i => Get (x i))
    · pt
    · pt
  · simp [IsEnumP, List.nodup_ofFn]
    exact Function.injective_id

lemma array_decode :
    CanPT (ALLP (n : ℕ) (a : Fin n → Token) (α : Fin n → Type u)
        [∀ i, PRep (α i)] (x : ∀ i, α i),
      array a ⟶ₚ (INPUTP i, a i ⟶ₚ Get (x i)) ⟶ₚ Get x) := by
  pt_intro n a α _ x _ h
  pt_apply array_table
  pt_apply array_lift n a
  · pt
  · pt_apply h pt_stop

lemma array_decode' :
    CanPT (ALLP (n : ℕ) (a : Fin n → Token) (α : Fin n → Type u)
        [∀ i, PRep (α i)] (x : ∀ i, α i) (p : Fin n → Prop),
      array a ⟶ₚ (INPUTP i, a i ⟶ₚ Ensure (p i) (Get (x i))) ⟶ₚ
        Ensure (∀ i, p i) (Get x)) := by
  pt_intro n a α _ x p _ h
  pt_obtain hp : Ensure (∀ i, p i) (array fun i => Get (x i))
  · rw [← array_ensure]
    pt_apply array_lift n a
    · pt
    · pt_apply h pt_stop
  pt_split
  · pt_apply array_table
    pt
  · exact hp

lemma choice_left :
    CanPT (ALLP a b, a ⟶ₚ choice a b) := by
  pt_intro a b _
  pt_use false
  pt_change (Get false ⋏ₚ a)
  pt

lemma choice_right :
    CanPT (ALLP a b, b ⟶ₚ choice a b) := by
  pt_intro a b _
  pt_use true
  pt_change (Get true ⋏ₚ b)
  pt

lemma choice_elim {s : Shape} :
    CanPT (ALLP (a b : Token) (t : PTask s),
      choice a b ⟶ₚ (a ⟶ₚ t) ⟶ₚ (b ⟶ₚ t) ⟶ₚ t) := by
  pt_intro a b t h l r
  pt_obtain c (hc) := h
  pt_destruct! c with [] []
  · pt_apply l
    pt_change (Get false ⋏ₚ a) at hc
    pt
  · pt_apply r
    pt_change (Get true ⋏ₚ b) at hc
    pt

lemma capped_intro :
    CanPT (ALLP (cap b : ℕ) (t : Token),
      Get (b ≤ cap) ⟶ₚ (ALLP _ : b ≤ cap, t) ⟶ₚ capped cap b t) := by
  pt_intro cap b t _ h
  pt_cases hb : b ≤ cap
  · pt
  · rw [capped, ite_eq_left hb]
    pt_split
    · pt
    · pt_apply h hb
  · rw [capped, ite_eq_right hb]
    pt

end OAI.NumberTheory.Transcendence.PeriodRelations.External
