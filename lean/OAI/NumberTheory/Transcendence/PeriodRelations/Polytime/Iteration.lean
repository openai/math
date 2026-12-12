module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Basic

/-!
# Quick growth, unary primitives, iteration
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Polytime

universe u v w

namespace PWord

@[simp] theorem size_nil : nil.size = 1 := rfl
@[simp] theorem size_pair (a b : PWord) : (pair a b).size = a.size + b.size + 1 := rfl

theorem size_pos (x : PWord) : 0 < x.size := by cases x <;> simp

theorem left_le (x : PWord) : x.left.size ≤ x.size := by
  cases x with
  | nil => exact le_rfl
  | pair a b => simp [left]; omega

theorem right_le (x : PWord) : x.right.size ≤ x.size := by
  cases x with
  | nil => exact le_rfl
  | pair a b => simp only [right,size_pair]; omega

@[simp] theorem size_unary (n : ℕ) : (unary n).size = 2*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [unary,size_pair,size_nil,ih]; omega

theorem len_le (x : PWord) : x.len ≤ x.size := by
  induction x with
  | nil => exact Nat.zero_le _
  | pair _ _ _ ih => rw [len,size_pair]; omega

@[simp] theorem len_unary (n : ℕ) : (unary n).len = n := by
  induction n <;> simp [unary,len, *]

@[simp] theorem left_pair (a b : PWord) : (pair a b).left = a := rfl
@[simp] theorem right_pair (a b : PWord) : (pair a b).right = b := rfl

end PWord

def Modest (a : PWord → ℕ) : Prop :=
  ∃ d : ℕ, ∀ x, a x ≤ (2+x.size)^d

namespace Modest

variable {a b : PWord → ℕ}

theorem mono (hb : Modest b) (h : ∀ x, a x ≤ b x) : Modest a :=
  hb.imp fun _ H x => (h x).trans (H x)

theorem const (n : ℕ) : Modest (fun _ => n) :=
  ⟨n, fun _ => (Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_left (Nat.le_add_right ..) _)⟩

theorem size : Modest PWord.size := ⟨1, by simp⟩

theorem mul (ha : Modest a) (hb : Modest b) : Modest (fun i => a i * b i) := by
  obtain ⟨d,hd⟩ := ha
  obtain ⟨e,he⟩ := hb
  exact ⟨d+e, fun x => by rw [pow_add]; exact Nat.mul_le_mul (hd x) (he x)⟩

theorem add (ha : Modest a) (hb : Modest b) : Modest (fun i => a i + b i) := by
  obtain ⟨d,hd⟩ := ha
  obtain ⟨e,he⟩ := hb
  refine ⟨d+e+1, fun x => ?_⟩
  calc
    a x + b x ≤ (2+x.size)^(d+e) + (2+x.size)^(d+e) := Nat.add_le_add
      ((hd _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
      ((he _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    _ ≤ _ := by rw [← mul_two,pow_succ]; exact Nat.mul_le_mul_left _ (by omega)

theorem pow (ha : Modest a) (n : ℕ) : Modest (fun i => a i ^ n) := by
  induction n with
  | zero => simpa using const 1
  | succ _ ih => simpa [pow_succ] using mul ih ha

theorem comp (ha : Modest a) {g : PWord → PWord}
    (hg : Modest fun i => (g i).size) : Modest (fun i => a (g i)) := by
  obtain ⟨d,hd⟩ := ha
  exact (((const 2).add hg).pow d).mono fun x => hd _

theorem unary (ha : Modest a) : Modest (fun i => (PWord.unary (a i)).size) := by
  simp only [PWord.size_unary]
  exact ((const 2).mul ha).add (const 1)

end Modest

namespace Quick

theorem modest {f} (h : Quick f) : Modest (fun x => (f x).size) := by
  induction h with
  | const => exact .const _
  | identity => exact .size
  | left => exact Modest.size.mono PWord.left_le
  | right => exact Modest.size.mono PWord.right_le
  | size => exact Modest.size.unary
  | len => exact (Modest.size.mono PWord.len_le).unary
  | comp _ _ ih jh => exact ih.comp jh
  | pair _ _ ih jh => exact (ih.add jh).add (.const 1)
  | cond _ _ _ _ ih jh =>
    exact (ih.add jh).mono fun x => by dsimp; split <;> simp
  | iter _ _ _ H => exact H.imp fun _ h x => h x _ le_rfl

theorem modest_len {f} (h : Quick f) : Modest (fun x => (f x).len) :=
  h.modest.mono fun _ => PWord.len_le _

/-- Free parameter in step; supply majorant. -/
theorem iterate {n : PWord → PWord} {f : PWord → PWord → PWord}
    {g : PWord → PWord} (hn : Quick n) (hf : Quick (fun x => f x.left x.right)) (hg : Quick g)
    {bound} (hb : Modest bound)
    (cap : ∀ x, ∀ i ≤ (n x).len, ((f x)^[i] (g x)).size ≤ bound x) :
    Quick (fun x => (f x)^[(n x).len] (g x)) := by
  let F := fun x : PWord => PWord.pair x.left (f x.left x.right)
  have eq (x : PWord) (i : ℕ) : F^[i] (.pair x (g x)) = .pair x ((f x)^[i] (g x)) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']; rfl
  have q : Quick (fun x => F^[(n x).len] (.pair x (g x))) := by
    refine Quick.iter (f := F) hn (.pair left hf) (.pair identity hg) ?_
    simp only [eq, PWord.size_pair]
    obtain ⟨d,hd⟩ := (Modest.size.add hb).add (.const 1)
    refine ⟨d, fun x i hi => le_trans ?_ (hd x)⟩
    exact Nat.add_le_add_right (Nat.add_le_add_left (cap x i hi) _) _
  simp only [eq] at q
  exact right.comp q

end Quick

def QN (f : PWord → ℕ) : Prop := Quick (fun x => .unary (f x))

namespace QN

variable {a b : PWord → ℕ}

theorem len : QN PWord.len := Quick.len
theorem size : QN PWord.size := Quick.size

theorem unary (ha : QN a) : Quick (fun x => .unary (a x)) := ha
theorem const (n : ℕ) : QN (fun _ => n) := Quick.const _

theorem comp (ha : QN a) {g} (hg : Quick g) : QN (fun x => a (g x)) :=
  ha.unary.comp hg

theorem modest (ha : QN a) : Modest a := by
  simpa only [PWord.len_unary] using ha.unary.modest_len

theorem succ (ha : QN a) : QN (fun x => (a x).succ) := Quick.pair (.const _) ha

theorem pred (ha : QN a) : QN (fun x => (a x).pred) := by
  have e (n : ℕ) : PWord.unary n.pred = (PWord.unary n).right := by cases n <;> rfl
  unfold QN
  simp only [e]
  exact Quick.right.comp ha

theorem loop (ha : QN a) (f : PWord → ℕ → ℕ) (v : PWord → ℕ → ℕ)
    (hf : QN (fun x => f x.left x.right.len))
    (h₀ : QN (fun x => v x 0))
    (hs : ∀ x i, f x (v x i) = v x (i+1))
    {bound} (hb : Modest bound) (cap : ∀ x, ∀ i ≤ a x, v x i ≤ bound x) :
    QN (fun x => v x (a x)) := by

  let F := fun (x y : PWord) => PWord.unary (f x y.len)
  have e (x : PWord) (i : ℕ) :
      (F x)^[i] (.unary (v x 0)) = .unary (v x i) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',ih]; simp [F,hs]
  obtain q := ha.unary.iterate (f := F) hf h₀.unary hb.unary (by
    simp only [PWord.len_unary,e,PWord.size_unary]
    intro x i hi; have := cap x i hi; omega)
  simpa only [QN,PWord.len_unary,e] using q

theorem add (ha : QN a) (hb : QN b) : QN (fun x => a x + b x) :=
  hb.loop (fun _ => Nat.succ) (fun x i => a x + i) (len.comp .right).succ ha
    (fun _ _ => rfl) (ha.modest.add hb.modest) (by simp)

theorem sub (ha : QN a) (hb : QN b) : QN (fun x => a x - b x) :=
  hb.loop (fun _ => Nat.pred) (fun x i => a x - i) (len.comp .right).pred ha
    (by intros; rw [Nat.pred_eq_sub_one]; omega) ha.modest (by simp)

theorem mul (ha : QN a) (hb : QN b) : QN (fun x => a x * b x) :=
  hb.loop (fun x i => i + a x) (fun x i => a x * i)
    ((len.comp .right).add (ha.comp .left)) (const 0)
    (fun _ _ => rfl) (ha.modest.mul hb.modest) (fun _ _ h => Nat.mul_le_mul_left _ h)

end QN

theorem Quick.test_le {a b : PWord → ℕ} (ha : QN a) (hb : QN b)
    {f g} (hf : Quick f) (hg : Quick g) :
    Quick (fun x => if a x ≤ b x then f x else g x) := by
  have e (x y : ℕ) : PWord.unary (x-y) = .nil ↔ x ≤ y := by
    rw [← Nat.sub_eq_zero_iff_le]
    cases x-y <;> simp [PWord.unary]
  simpa only [e] using (ha.sub hb).unary.cond hf hg

/-! ### Unary ops -/

theorem unary_lift₂ {f : ℕ → ℕ → ℕ}
    (h : QN (fun x => f x.left.len x.right.len)) :
    CanPT (ApplyP₂ f) := by
  pt_intro a b
  pt_via f (PWord.pair (.unary a) (.unary b)).left.len
    (PWord.pair (.unary a) (.unary b)).right.len
  · pt_rep
    pt_apply (quick_apply h.unary) (.pair (.unary a) (.unary b))
    pt
  · simp

@[pt_rule] theorem nat_add : CanPT (ApplyP₂ (fun a b : ℕ => a + b)) :=
  unary_lift₂ (QN.add (QN.len.comp .left) (QN.len.comp .right))

@[pt_rule] theorem nat_mul : CanPT (ApplyP₂ (fun a b : ℕ => a * b)) :=
  unary_lift₂ (QN.mul (QN.len.comp .left) (QN.len.comp .right))

@[pt_rule] theorem nat_sub : CanPT (ApplyP₂ (fun a b : ℕ => a - b)) :=
  unary_lift₂ (QN.sub (QN.len.comp .left) (QN.len.comp .right))

@[pt_rule] theorem nat_succ : CanPT (ApplyP Nat.succ) := by
  pt_intro n
  rw [Nat.succ_eq_add_one]
  pt

@[pt_rule] theorem nat_pred : CanPT (ApplyP Nat.pred) := by
  pt_intro n
  rw [Nat.pred_eq_sub_one]
  pt

@[pt_rule] theorem nil_test : CanPT (INPUTP x : PWord, Get (x = .nil)) := by
  have H (x : PWord) : Get (x = .nil) =
      Get (if x = .nil then PWord.unary 1 else PWord.nil) := by
    change Get (@decide _ (Classical.propDecidable _)) = _
    split
    · rename_i h; rw [@decide_eq_true _ (Classical.propDecidable _) h]; rfl
    · rename_i h; rw [@decide_eq_false _ (Classical.propDecidable _) h]; rfl
  simp only [H]
  exact quick_apply (.cond .identity (.const _) (.const _))

@[pt_rule] theorem nat_le : CanPT (ApplyP₂ (fun a b : ℕ => a ≤ b)) := by
  pt_intro a b
  pt_via (PWord.unary (a-b) = .nil)
  · pt
  · rw [← Nat.sub_eq_zero_iff_le]; cases a-b <;> simp [PWord.unary]

@[pt_rule] theorem nat_lt : CanPT (ApplyP₂ (fun a b : ℕ => a < b)) := by
  pt_intro a b
  rw [← not_le]
  pt

@[pt_rule] theorem nat_eq : CanPT (EqP ℕ) := by
  pt_intro a b
  rw [le_antisymm_iff]
  pt

@[pt_rule] theorem nat_min : CanPT (ApplyP₂ (fun a b : ℕ => min a b)) := by
  pt_intro a b
  rw [min_def]
  pt

@[pt_rule] theorem nat_max : CanPT (ApplyP₂ (fun a b : ℕ => max a b)) := by
  pt_intro a b
  rw [max_def]
  pt

/-! ### Bounded iteration -/

theorem little_size {n : ℕ} {w : PWord} (h : (Little n).accepts w) : n ≤ w.len := by
  obtain ⟨m,hm,(e : w = _)⟩ := h
  rw [e,PWord.len_unary]; exact hm

private def clip (cap : ℕ) (x : PWord) : PWord :=
  if x.size ≤ cap then x else .nil

private theorem clip_size (cap : ℕ) (x : PWord) : (clip cap x).size ≤ cap + 1 := by
  unfold clip
  split
  · omega
  · simp

private theorem quick_clip {cap} (hc : QN cap) {f} (hf : Quick f) :
    Quick (fun x => clip (cap x) (f x)) :=
  Quick.test_le (QN.size.comp hf) hc hf (.const _)

private theorem rawLoopPT :
    CanPT (ALLP n : ℕ, ALLP A : ℕ → PTask wₚ,
      (Get n ∧ₚ A 0 ∧ₚ
        (ALLP (i : ℕ) (_ : i < n), A i ⟶ₚ A (i+1)) ∧ₚ
        (ALLP (i : ℕ) (_ : i ≤ n), ShortTask (A i))) ⟶ₚ A n) := by
  let step (f : R wₚ → R wₚ) (c : R wₚ) (w : PWord) :=
    clip (ULift.down c).len (ULift.down (f (ULift.up w)))

  refine ⟨fun a => ULift.up
    ((step a.2.2.1 a.2.2.2)^[(ULift.down a.1).len] (ULift.down a.2.1)), ?_, ?_⟩
  · intro _ _ a ha
    have hn : Quick (fun x => ULift.down (a x).1) := ha.1
    have hg : Quick (fun x => ULift.down (a x).2.1) := ha.2.1
    have hc : Quick (fun x => ULift.down (a x).2.2.2) := ha.2.2.2
    refine hn.iterate (f := fun x => step (a x).2.2.1 (a x).2.2.2) ?_ hg
      (hg.modest.add (hc.modest_len.add (.const 1))) ?_
    · exact quick_clip (QN.len.comp (hc.comp .left))
        (ha.2.2.1 _ Quick.left (fun x => ULift.up x.right) Quick.right)
    · intro x i _
      cases i with
      | zero => exact Nat.le_add_right ..
      | succ _ =>
        rw [Function.iterate_succ_apply']
        exact (clip_size ..).trans (Nat.le_add_left ..)
  · rintro n A ⟨⟨w⟩,⟨init⟩,f,c⟩ ⟨(hw : w = _),hi,hf,hc⟩
    change (A n).accepts ((step f c)^[w.len] init)
    rw [hw,PWord.len_unary]
    suffices ∀ i ≤ n, (A i).accepts ((step f c)^[i] init) from this n le_rfl
    intro i h
    induction i with
    | zero => exact hi
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have e := hf i h _ (ih (by omega))
      unfold step clip at *
      rw [ite_eq_left]
      · exact e
      · exact little_size (hc _ h _ e)

/-! ### Bounding -/

theorem little_le :
    CanPT (ALLP n m : ℕ, Little m ⟶ₚ ALLP _ : n ≤ m, Little n) := by
  pt_intro n m h hm
  pt_obtain k hk := h
  pt_use k
  · pt
  · exact hm.trans hk

@[pt_rule low] theorem little_get :
    CanPT (INPUTP n : ℕ, Little n) := by
  pt_intro n
  pt_use n
  · pt
  · exact le_rfl

/-- Expose a simultaneous upper bound. Works even for empty hidden families. -/
theorem boundPT :
    CanPT (ALLP (α : Sort u) (f : α → ℕ),
      (ALLP i, Little (f i)) ⟶ₚ FINDP b, ∀ i, f i ≤ b) := by
  pt_intro α f h
  pt_obtain w hw := asWord (ALLP i, Little (f i))
  · pt_apply h pt_stop
  pt_use w.len
  · pt
  · exact fun i => little_size (hw i)

theorem via_boundPT :
    CanPT (ALLP (α : Sort u) (f : α → ℕ) (n : ℕ),
      (ALLP i, Little (f i)) ⟶ₚ ALLP _ : ∀ m, (∀ i, f i ≤ m) → n ≤ m,
      Little n) := by
  pt_intro α f n h H
  pt_obtain b hb := boundPT α f
  · pt_apply h pt_stop
  pt_use b
  · pt
  · exact H b hb

@[pt_rule] theorem little_add :
    CanPT (ALLP a b : ℕ, Little a ⟶ₚ Little b ⟶ₚ Little (a+b)) := by
  pt_intro a b ha hb
  pt_obtain a' ha' := ha
  pt_obtain b' hb' := hb
  pt_use a'+b'
  · pt
  · exact Nat.add_le_add ha' hb'

@[pt_rule] theorem little_mul :
    CanPT (ALLP a b : ℕ, Little a ⟶ₚ Little b ⟶ₚ Little (a*b)) := by
  pt_intro a b ha hb
  pt_obtain a' ha' := ha
  pt_obtain b' hb' := hb
  pt_use a'*b'
  · pt
  · exact Nat.mul_le_mul ha' hb'

@[pt_rule] theorem little_max :
    CanPT (ALLP a b : ℕ, Little a ⟶ₚ Little b ⟶ₚ Little (max a b)) := by
  pt_intro a b ha hb
  pt_obtain a' ha' := ha
  pt_obtain b' hb' := hb
  pt_use max a' b'
  · pt
  · exact max_le_max ha' hb'

@[pt_rule] theorem little_succ :
    CanPT (ALLP n : ℕ, Little n ⟶ₚ Little n.succ) := by
  pt_intro n _
  rw [Nat.succ_eq_add_one]
  pt

@[pt_rule] theorem short_pack :
    CanPT (ALLP A B : PTask wₚ, ShortTask A ⟶ₚ ShortTask B ⟶ₚ ShortTask (A ⋏ₚ B)) := by
  pt_intro A B L R w h
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  pt_have := L a ha
  pt_have := R b hb
  rw [PWord.size_pair]
  pt

@[pt_rule] theorem short_some :
    CanPT (ALLP (α : Sort u) (A : α → PTask wₚ),
      (ALLP x, ShortTask (A x)) ⟶ₚ ShortTask (SomeP A)) := by
  pt_intro α A S w h
  obtain ⟨x,h⟩ := h
  pt_apply S x w h

@[pt_rule] theorem short_ensure :
    CanPT (ALLP (p : Prop) (A : PTask wₚ),
      (ALLP _ : p, ShortTask A) ⟶ₚ ShortTask (Ensure p A)) := by
  pt_intro p A S w h
  pt_apply S h.1 w h.2

@[pt_rule] theorem short_get :
    CanPT (ALLP (α : Sort u) [PRep α] (x : α),
      ShortP x ⟶ₚ ShortTask (Get x)) := by
  pt_intro α _ x h
  pt_apply h pt_stop

@[pt_rule] theorem short_find :
    CanPT (ALLP (α : Sort u) [PRep α] (p : α → Prop),
      (ALLP (x : α) (_ : p x), ShortP x) ⟶ₚ ShortTask (FindP p)) := by
  pt_intro α _ p S w h
  obtain ⟨x,hx,h⟩ := h
  pt_apply S x hx w h

@[pt_rule] theorem short_nat :
    CanPT (ALLP n : ℕ, Little n ⟶ₚ ShortP n) := by
  pt_intro n _ w h
  rw [show w = PWord.unary n from h,PWord.size_unary]
  pt

/-- Bounded iteration.

```
pt_apply loopShortPT n (fun i => invariant i)
```
Places four tasks on the stack:
* Provide n.
* Provide initialization.
* Compute the step on realizers (gets i).
* Provide a length bound for **all** valid realizers (doesn't get i!).
-/
theorem loopShortPT :
    CanPT (INPUTP n : ℕ, ALLP A : ℕ → PTask wₚ,
      A 0 ⟶ₚ (INPUTP i, ALLP _ : i < n, A i ⟶ₚ A (i+1)) ⟶ₚ
      (ALLP (i : ℕ) (_ : i ≤ n), ShortTask (A i)) ⟶ₚ A n) := by
  pt_intro n A init step bound
  pt_apply rawLoopPT n (fun i => Get i ⋏ₚ A i) pt_snd
  pt_split
  · pt
  pt_split
  · pt
  pt_split
  · pt_intro i hi _
    pt_split
    · pt
    · pt_apply step i hi <;> pt
  · pt_intro i hi
    pt_have : Little i
    · pt_apply little_le i n pt_arrow hi
      pt
    pt

/-- Deterministic. -/
theorem iterShortPT :
    CanPT (INPUTP n : ℕ, ALLP (α : Type u) [PRep α] (v : ℕ → α),
      Get (v 0) ⟶ₚ
      (INPUTP i, ALLP _ : i < n, Get (v i) ⟶ₚ Get (v (i+1))) ⟶ₚ
      (ALLP (i : ℕ) (_ : i ≤ n), ShortP (v i)) ⟶ₚ Get (v n)) := by
  pt_intro n α _ v _ _ _
  pt_apply loopShortPT n (fun i => Get (v i)) <;> pt

/-! ### Packing task tables -/

/-- Sum-of-sizes of packed list entries. -/
theorem PWord.size_ofList (l : List PWord) :
    (ofList l).size = (l.map size).sum + l.length + 1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (pair a (ofList l)).size = _
    rw [size_pair,ih,List.map_cons,List.sum_cons,List.length_cons]; omega

/-- Quick tabulation. -/
theorem Quick.tabulate {n} (hn : QN n) {f : PWord → ℕ → PWord}
    (hf : Quick (fun x => f x.left x.right.len)) :
    Quick (fun x => PWord.ofList ((List.range (n x)).map (f x))) := by
  -- reverse-order loop
  let step (x w : PWord) :=
    PWord.pair (f x (n x - (w.len + 1))) w
  have qs : Quick (fun x => step x.left x.right) := by
    have h := hf.comp (.pair .left (((hn.comp .left).sub (QN.len.comp .right).succ).unary))
    simp only [Function.comp_def,PWord.left_pair,PWord.right_pair,PWord.len_unary] at h
    exact h.pair .right
  obtain ⟨d, hd⟩ := hf.modest
  let B (x : PWord) := (2 + (x.size + (PWord.unary (n x)).size + 1))^d
  have b : Modest B :=
    ((Modest.const 2).add ((Modest.size.add hn.unary.modest).add (.const 1))).pow d
  have s (x w : PWord) : (step x w).size ≤ w.size + (B x + 1) := by
    let i := n x - (w.len + 1)

    have hs : (f x i).size ≤ B x := by
      specialize hd (.pair x (.unary i))
      simp only [PWord.left_pair,PWord.right_pair,PWord.len_unary,PWord.size_pair] at hd
      apply hd.trans
      apply Nat.pow_le_pow_left
      rw [PWord.size_unary,PWord.size_unary]; omega
    unfold i at hs; unfold step; rw [PWord.size_pair]; omega
  have q := hn.unary.iterate (f := step) qs (.const .nil)
    ((hn.modest.mul (b.add (.const 1))).add (.const 1)) (by
      simp only [PWord.len_unary]
      intro x i hi
      refine le_trans (b := i * (B x + 1) + 1) ?_ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) _)
      clear hi
      induction i with
      | zero => simp
      | succ i ih =>
        rw [Function.iterate_succ_apply',Nat.succ_mul]
        exact (s x _).trans (by omega))
  have e (x : PWord) (i : ℕ) (hi : i ≤ n x) :
      (step x)^[i] .nil = PWord.ofList (((List.range (n x)).drop (n x - i)).map (f x)) ∧
      ((step x)^[i] .nil).len = i := by
    induction i with
    | zero => rw [Nat.sub_zero,List.drop_eq_nil_of_le (by simp)]; exact ⟨rfl,rfl⟩
    | succ i ih =>
      specialize ih (by omega)
      rw [Function.iterate_succ_apply']
      constructor
      · have lt : n x - (i+1) < (List.range (n x)).length := by rw [List.length_range]; omega
        unfold step at *
        rw [ih.2,List.drop_eq_getElem_cons lt,List.getElem_range,
          show n x - (i+1)+1 = n x - i by omega, ih.1]; rfl
      · exact congrArg Nat.succ ih.2
  simpa [fun x => (e x _ le_rfl).1] using q

theorem packList_ext {A : List (PTask wₚ)} {ws : List PWord}
    (hlen : A.length = ws.length)
    (h : ∀ (i : ℕ) (hi : i < A.length), A[i].accepts ws[i]) :
    (PackListP A).accepts (PWord.ofList ws) := by
  induction A generalizing ws with
  | nil => cases ws <;> [exact rfl; simp at hlen]
  | cons a A ih =>
    cases ws with
    | nil => simp at hlen
    | cons w ws =>
      refine ⟨_,_,h 0 (by simp),ih (ws := ws) (by simpa using hlen) ?_,rfl⟩
      exact fun i hi => h (i+1) (by simpa using hi)

@[pt_rule] theorem tabListPT :
    CanPT (ALLP l : List (PTask wₚ),
      Get l.length ⟶ₚ (INPUTP i : ℕ, ALLP h : i < l.length, l[i]) ⟶ₚ PackListP l) := by
  let f (g : R wₚ → R wₚ) (i : ℕ) := ULift.down (g (ULift.up (PWord.unary i)))
  refine ⟨fun w g => ULift.up
    (PWord.ofList ((List.range (ULift.down w).len).map (f g))), ?_, ?_⟩

  · intro _ _ w hw r hr g hg
    exact Quick.tabulate (f := fun x => f (g x))
      (QN.len.comp (Quick.comp (f := fun x => ULift.down (w x)) hw hr))
      (hg _ Quick.left (fun x => ULift.up (PWord.unary x.right.len)) (QN.len.comp .right).unary)
  · rintro l ⟨w⟩ (hw : w = _) g hg
    change (PackListP l).accepts (PWord.ofList ((List.range w.len).map (f g)))
    rw [hw,PWord.len_unary]
    refine packList_ext (by simp) ?_
    intro i hi
    rw [List.getElem_map,List.getElem_range]
    exact hg i _ rfl hi

@[simp] theorem packList_nil : PackListP [] = Get PWord.nil := rfl
theorem packList_cons (a : PTask wₚ) (l) : PackListP (a::l) = (a ⋏ₚ PackListP l) := rfl

theorem packList_len {l : List (PTask wₚ)} {w}
    (h : (PackListP l).accepts w) : w.len = l.length := by
  induction l generalizing w with
  | nil => rw [show w = .nil from h]; rfl
  | cons _ _ ih =>
    obtain ⟨_,_,_,hb,rfl⟩ := h
    rw [PWord.len,ih hb]; rfl

theorem packList_entry {l : List (PTask wₚ)} {w}
    (h : (PackListP l).accepts w) (i : ℕ) (hi : i < l.length) :
    l[i].accepts (PWord.right^[i] w).left := by
  induction l generalizing w i with
  | nil => simp at hi
  | cons _ _ ih =>
    obtain ⟨_,_,ha,hb,rfl⟩ := h
    cases i with
    | zero => exact ha
    | succ i => exact ih hb i (by simpa using hi)

theorem PWord.rights_size (i) (w : PWord) : (right^[i] w).size ≤ w.size := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (right_le _).trans ih

@[pt_rule] theorem short_word :
    CanPT (ALLP w : PWord, Little w.size ⟶ₚ ShortP w) := by
  pt_intro w _ v h
  rw [show v = w from h]
  pt

@[pt_rule] theorem rightsPT :
    CanPT (INPUTP (i : ℕ) (w : PWord), Get (PWord.right^[i] w)) := by
  pt_intro i w
  pt_apply iterShortPT i PWord (fun j => PWord.right^[j] w)
  · pt
  · rw [Function.iterate_zero_apply]; pt
  · pt_intro j _ _
    rw [Function.iterate_succ_apply']
    pt
  · pt_intro j _
    pt_apply short_word
    pt_apply little_le _ w.size pt_arrow (PWord.rights_size j w)
    pt

theorem packEntryPT :
    CanPT (ALLP l : List (PTask wₚ), PackListP l ⟶ₚ
      INPUTP i : ℕ, ALLP h : i < l.length, l[i]) := by
  pt_intro l hl i hi
  pt_obtain w hw := asWord (PackListP l)
  · pt_apply hl pt_stop
  pt_apply ofWord _ _ (packList_entry hw i hi)
  pt

/-- Make bounds uniform over bounded integer indices, which may include promises.
Doesn't need to check the promise! -/
theorem gatherPT :
    CanPT (INPUTP n : ℕ, ALLP (α : ℕ → Sort u) (f : ∀ i, α i → ℕ),
      (INPUTP i : ℕ, ALLP (_ : i ≤ n) (x : α i), Little (f i x)) ⟶ₚ
      ALLP (i : ℕ) (_ : i ≤ n) (x : α i), Little (f i x)) := by
  pt_intro n α f h
  pt_obtain w hw := asWord (PackListP
    ((List.range (n+1)).map fun i => ALLP x, Little (f i x)))
  · pt_apply tabListPT
    · rw [List.length_map,List.length_range]
      pt
    · pt_intro i hi
      rw [List.getElem_map,List.getElem_range]
      pt_apply h i (by simpa using hi)
      pt
  pt_intro i hi x
  pt_use w.size
  · pt
  · have e := packList_entry hw i (by simpa)
    rw [List.getElem_map,List.getElem_range] at e
    exact (little_size (e x)).trans ((PWord.len_le _).trans
      ((PWord.left_le _).trans (PWord.rights_size i w)))

theorem gatherShortPT :
    CanPT (INPUTP n : ℕ, ALLP A : ℕ → PTask wₚ,
      (INPUTP i : ℕ, ALLP _ : i ≤ n, ShortTask (A i)) ⟶ₚ
      ALLP (i : ℕ) (_ : i ≤ n), ShortTask (A i)) := by
  pt_intro n A h i hi w hw
  pt_apply gatherPT n (fun j => {v // (A j).accepts v}) (fun _ v => v.1.size)
    i hi ⟨w,hw⟩
  · pt
  · pt_intro j hj v
    pt_apply h j hj _ v.property
    pt

/-- The bounded iteration rule. As `loopShortPT`, giving i as input
to bound tasks. `iterPT` for deterministic states. -/
theorem loopPT :
    CanPT (INPUTP n : ℕ, ALLP A : ℕ → PTask wₚ,
      A 0 ⟶ₚ (INPUTP i, ALLP _ : i < n, A i ⟶ₚ A (i+1)) ⟶ₚ
      (INPUTP i, ALLP _ : i ≤ n, ShortTask (A i)) ⟶ₚ A n) := by
  pt_intro n A _ _ h
  pt_apply loopShortPT n A
  · pt
  · pt
  · pt
  · pt_apply gatherShortPT n A <;> pt

/-- Iterate with deterministic states. Supply
n, initial state, step, and a bound on the representation length
of any intermediate state (algorithm given the index, **not** the state). -/
theorem iterPT :
    CanPT (INPUTP n : ℕ, ALLP (α : Type u) [PRep α] (v : ℕ → α),
      Get (v 0) ⟶ₚ
      (INPUTP i, ALLP _ : i < n, Get (v i) ⟶ₚ Get (v (i+1))) ⟶ₚ
      (INPUTP i, ALLP _ : i ≤ n, ShortP (v i)) ⟶ₚ Get (v n)) := by
  pt_intro n α _ v _ _ _
  pt_apply loopPT n (fun i => Get (v i)) <;> pt

end OAI.NumberTheory.Transcendence.PeriodRelations.Polytime
