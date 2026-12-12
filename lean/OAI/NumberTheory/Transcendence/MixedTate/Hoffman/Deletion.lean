module

public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.PolylogCoeff

/-!
# Deletion operators

Preparations for the confluence argument based on Minoru Hirose,
*Confluence relations, Hoffman basis over ℤ_(2), and the
Deligne–Drinfeld conjecture*, arXiv:2610.23719.

Here we set up the algebraic differential operators for words, which
delete one letter at a time with a coefficient depending on the two
neighbors. We check their commutation laws locally (via an expansion
at the first two letters useful also later for the doubling argument).
We define the kernel condition: after applying any sequence of certain
deletions and projecting away all auxiliary letters, coefficients are
even. We'll show the kernel condition is stable under more operators,
corresponding roughly to Lemma 12 of Hirose's paper. We show it is stable
under doubling on legal words as well.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

namespace Confluence
open Letter

/-- Integral polynomials in the letters (we don't need multiplication). -/
abbrev Poly := W →₀ ℤ

def word (w : W) : Poly := Finsupp.single w 1

@[simp] theorem word_apply (v w : W) : word v w = if v = w then 1 else 0 :=
  Finsupp.single_apply

variable {P Q : Poly} {w : W} {a b l : Letter}

section
variable {M : Type*} [AddCommGroup M]

/-- Linear extension. -/
def extend (f : W → M) : Poly →+ M := (Finsupp.linearCombination ℤ f).toAddMonoidHom

@[simp] theorem extend_word (f : W → M) (w : W) : extend f (word w) = f w := by
  simp [extend, word]

end

/-- Polynomial supported on the indicated words. -/
def On (p : W → Prop) (P : Poly) : Prop := ∀ ⦃w⦄, P w ≠ 0 → p w

namespace On

variable {p q : W → Prop}

theorem mono (hp : On p P) (h : ∀ w, p w → q w) : On q P :=
  fun _ hw => h _ (hp hw)

theorem and (hp : On p P) (hq : On q P) : On (fun w => p w ∧ q w) P :=
  fun _ hw => ⟨hp hw, hq hw⟩

theorem zero : On p 0 := fun _ hw => (hw rfl).elim

theorem single (hw : p w) : On p (word w) := by
  intro v hv
  simp at hv
  exact hv ▸ hw

theorem add (hp : On p P) (hq : On p Q) : On p (P + Q) := by
  intro w hw
  by_cases h : P w = 0
  · exact hq (by simpa [h] using hw)
  · exact hp h

theorem neg (hp : On p P) : On p (-P) :=
  fun _ hw => hp (by simpa using hw)

theorem sub (hp : On p P) (hq : On p Q) : On p (P - Q) := by
  rw [sub_eq_add_neg]; exact hp.add hq.neg

theorem smul (hp : On p P) (k : ℤ) : On p (k • P) :=
  fun _ hw => hp (fun h => hw (by simp [h]))

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Poly} (h : ∀ i ∈ s, On p (f i)) :
    On p (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

@[elab_as_elim] theorem induct (h : On p P)
    {motive : Poly → Prop}
    (zero : motive 0)
    (word : ∀ w, p w → motive (word w))
    (add : ∀ P Q, motive P → motive Q → motive (P+Q))
    (neg : ∀ P, motive P → motive (-P)) : motive P := by
  let H : AddSubgroup Poly :=
    ⟨⟨⟨{P | motive P}, add _ _⟩, zero⟩, neg _⟩
  change P ∈ H
  rw [← P.sum_single, Finsupp.sum]
  refine H.sum_mem fun w hw => ?_
  replace hw := word w (h (Finsupp.mem_support_iff.mp hw))
  simpa [Confluence.word] using H.zsmul_mem (show Confluence.word w ∈ H from hw) (P w)

theorem map (h : On p P) {f : Poly →+ Poly} (hf : ∀ w, p w → On q (f (word w))) :
    On q (f P) := by
  refine h.induct ?_ hf ?_ ?_
  · rw [map_zero]; exact zero
  · exact fun _ _ hp hq => by rw [map_add]; exact hp.add hq
  · exact fun _ hp => by rw [map_neg]; exact hp.neg

end On

@[elab_as_elim] theorem poly_induction {motive : Poly → Prop}
    (zero : motive 0) (word : ∀ w, motive (word w))
    (add : ∀ P Q, motive P → motive Q → motive (P+Q))
    (neg : ∀ P, motive P → motive (-P))
    (P : Poly) : motive P :=
  (show On (fun _ => True) P from fun _ _ => trivial).induct zero (fun w _ => word w) add neg

def cons (a : Letter) := extend (fun w => word (a :: w))

@[simp] theorem cons_word (a : Letter) (w : W) : cons a (word w) = word (a :: w) :=
  extend_word ..

/-! ## Deletion -/

abbrev Weight := Letter → Letter → ℤ

def head (w : W) : Letter := w.head?.getD X

@[simp] theorem head_nil : head [] = X := rfl
@[simp] theorem head_cons (a : Letter) (w : W) : head (a :: w) = a := rfl

def delAux (p : Weight) : W → Letter → Poly
  | [] => fun _ => 0
  | a :: w => fun l =>
      cons a (delAux p w a) + (p a l - p a (head w)) • word w

/-- Delete a letter a with coefficient p(a,left) − p(a,right),
where the left boundary is l, right boundary X. -/
def del (p : Weight) (l : Letter) : Poly →+ Poly :=
  extend fun w => delAux p w l

variable {p q : Weight}

@[simp] theorem del_nil (p : Weight) (l : Letter) : del p l (word []) = 0 := by
  rw [del, extend_word]; rfl

theorem del_cons (p : Weight) (l a : Letter) (w : W) :
    del p l (word (a :: w)) =
      cons a (del p a (word w)) + (p a l - p a (head w)) • word w := by
  simp only [del, extend_word]
  rfl

theorem del_add (p q : Weight) (l : Letter) (P : Poly) :
    del (p + q) l P = del p l P + del q l P := by
  induction P using poly_induction with
  | zero => simp
  | add _ _ hp hq => rw [map_add, map_add, map_add, hp, hq, add_add_add_comm]
  | neg _ hp => rw [map_neg, map_neg, map_neg, hp, neg_add]
  | word w =>
    induction w generalizing l with
    | nil => simp
    | cons a w ih =>
      rw [del_cons, del_cons, del_cons, ih, map_add]
      simp only [Pi.add_apply]
      rw [add_sub_add_comm, add_smul, add_add_add_comm]

def prev (l : Letter) (u : W) : Letter := u.getLast?.getD l

@[simp] theorem prev_nil : prev l [] = l := rfl
@[simp] theorem prev_cons : prev l (a :: w) = prev a w := by
  cases w <;> simp [prev]
  rw [List.getLast?_eq_some_getLast (by simp)]
  rfl

def Cut (p : Weight) (l : Letter) (w w' : W) : Prop :=
  ∃ u a v, w = u ++ a :: v ∧ w' = u ++ v ∧ p a (prev l u) ≠ p a (head v)

theorem on_del (p : Weight) (l : Letter) (w : W) :
    On (Cut p l w) (del p l (word w)) := by
  induction w generalizing l with
  | nil => rw [del_nil]; exact .zero
  | cons a w ih =>
    rw [del_cons]
    refine On.add ((ih a).map ?_) ?_
    · rintro _ ⟨u,b,v,rfl,rfl,h⟩
      rw [cons_word]
      exact .single ⟨a :: u, b, v, rfl, rfl, by simpa⟩
    · by_cases h : p a l = p a (head w)
      · rw [h, sub_self, zero_smul]; exact .zero
      · exact On.smul (.single ⟨[], a, w, rfl, rfl, h⟩) _

namespace Cut

variable {w' : W}

theorem sublist (h : Cut p l w w') : List.Sublist w' w := by
  obtain ⟨u,a,v,rfl,rfl,_⟩ := h
  exact (List.Sublist.refl u).append (List.sublist_cons_of_sublist a (List.Sublist.refl v))

theorem length (h : Cut p l w w') : w.length = w'.length + 1 := by
  obtain ⟨u,a,v,rfl,rfl,_⟩ := h
  simp; omega

theorem head_ok (h : Cut p l w w') (hw : w.head? ≠ some l) :
    w'.head? ≠ some l := by
  obtain ⟨u,a,v,rfl,rfl,h⟩ := h
  cases u with
  | nil =>
    simp at h ⊢
    intro hv
    simp [head,hv] at h
  | cons => simpa using hw

theorem end_ok (h : Cut p l w w') (hw : EndOK w) :
    EndOK w' := by
  obtain ⟨u,a,v,rfl,rfl,h⟩ := h
  cases v with
  | nil =>
    rw [List.append_nil]
    intro hu
    simp [prev,hu] at h
  | cons => simpa [EndOK] using hw

theorem cons_end_ok (h : Cut p l w w') (hw : EndOK w) :
    EndOK (l :: w') := by
  refine endOK_cons.mpr ⟨h.end_ok hw, ?_⟩
  rintro rfl rfl
  obtain ⟨u,a,v,_,he,h⟩ := h
  obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp he.symm
  simp at h

theorem legal (h : Cut p Y w w') (hw : Legal w) :
    Legal w' := ⟨h.end_ok hw.ok, h.head_ok hw.first⟩

end Cut

/-! ## Pure projection -/

open scoped Classical in
def proj : Poly →+ Poly :=
  extend fun w => if IsPure w then word w else 0

theorem IsPure.proj_eq (hp : IsPure w) : proj (word w) = word w := by
  rw [proj, extend_word, ite_eq_left hp]

theorem proj_eq_zero (hp : ¬ IsPure w) : proj (word w) = 0 := by
  rw [proj, extend_word, ite_eq_right hp]

theorem On.proj_zero (h : On (fun w => ¬ IsPure w) P) : proj P = 0 := by
  refine h.induct (map_zero _) (fun w hw => proj_eq_zero hw) ?_ ?_
  · intro _ _ hp hq; rw [map_add,hp,hq,zero_add]
  · intro _ hp; rw [map_neg,hp,neg_zero]

def Base (a : Letter) : Prop := a = X ∨ a = Y

theorem IsPure.base (hp : IsPure w) (ha : a ∈ w) : Base a := by
  cases a
  · left; rfl
  · right; rfl
  · exact False.elim (hp _ ha)

/-- Projection vanishes when comparing neighbors X and Y gives no change. -/
theorem proj_del_zero (hp : ∀ a, p a X = p a Y) (P : Poly) :
    proj (del p Y P) = 0 := by
  induction P using poly_induction with
  | zero => simp
  | add _ _ h g => rw [map_add,map_add,h,g,zero_add]
  | neg _ h => rw [map_neg,map_neg,h,neg_zero]
  | word w =>
    refine ((on_del p Y w).mono ?_).proj_zero
    rintro _ ⟨u, a, v, -, rfl, h⟩ hpure
    have hb : Base (prev Y u) := by
      rw [prev]
      cases h : u.getLast? with
      | none => right; rfl
      | some => exact hpure.base (List.mem_append_left v (List.mem_of_getLast? h))
    have hb' : Base (head v) := by
      cases v
      · left; rfl
      · exact hpure.base (by simp)
    apply h
    rcases hb with e|e <;> rcases hb' with e'|e' <;> simp [e, e', hp]

private theorem diag_aux (hp : ∀ a b, a ≠ b → p a b = 0)
    (hw : EndOK (a :: w)) (l : Letter) :
    del p l (word (a :: w)) = (p a l) • word w := by
  induction w generalizing a l with
  | nil =>
    have h := (endOK_cons.mp hw).2 rfl
    simp [del_cons, hp a X h]
  | cons b w ih =>
    rw [del_cons, ih (endOK_cons.mp hw).1, map_zsmul, cons_word, head_cons]
    by_cases h : a = b
    · subst b
      rw [← add_smul]
      congr 1
      abel
    · rw [hp _ _ h, hp _ _ (Ne.symm h), zero_smul, zero_add, sub_zero]

/-- The diagonal of the kernel doesn't matter on legal words. -/
theorem On.del_congr (h : On Legal P) (hp : ∀ a b, a ≠ b → p a b = q a b) :
    del p Y P = del q Y P := by
  refine h.induct (by simp) ?_ ?_ ?_
  · intro w hw
    cases w with
    | nil => simp
    | cons a w =>
      have hdiag : ∀ a b, a ≠ b → (p - q) a b = 0 :=
        fun a b hab => sub_eq_zero.mpr (hp a b hab)
      conv_lhs => rw [← sub_add_cancel p q, del_add]
      rw [diag_aux hdiag hw.ok, hdiag a Y (legal_cons.mp hw).2, zero_smul, zero_add]
  · intro _ _ h g; rw [map_add,map_add,h,g]
  · intro _ h; rw [map_neg,map_neg,h]

/-- Unordered pair kernel. -/
def pair (a b : Letter) : Weight :=
  fun i j => if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 1 else 0

theorem pair_comm (a b : Letter) : pair a b = pair b a := by
  funext i j
  simp [pair, or_comm]

abbrev D (a b : Letter) : Poly →+ Poly := del (pair a b) Y

theorem D_comm (a b : Letter) : D a b = D b a := by unfold D; rw [pair_comm]

theorem On.proj_YX (h : On Legal P) : proj (D Y X P) = 0 := by
  let p : Weight := fun a b => if (a = X ∨ a = Y) ∧ (b = X ∨ b = Y) then 1 else 0
  rw [D, h.del_congr (q := p)]
  · exact proj_del_zero (by simp [p]) P
  · intro a b ne
    cases a <;> cases b <;> first | rfl | contradiction

theorem On.del_legal (h : On Legal P) (p : Weight) : On Legal (del p Y P) :=
  h.map fun w hw => (on_del p Y w).mono (fun _ hc => hc.legal hw)

/-! ## Local second derivative and commutation -/

/-- Corner scalar in the second derivative. -/
def corner (p q : Weight) (l a b : Letter) : ℤ :=
  (q a l - q a b) * (p b l - p b a)

theorem del_cons_cons (p : Weight) (l a b : Letter) (P : Poly) :
    del p l (cons a (cons b P)) =
      cons a (del p a (cons b P)) + (p a l - p a b) • cons b P := by
  induction P using poly_induction with
  | zero => simp
  | add _ _ h g => simp only [map_add, h, g, smul_add]; rw [add_add_add_comm]
  | neg _ h => simp only [map_neg, h, smul_neg, neg_add]
  | word w => rw [cons_word, cons_word, del_cons, head_cons]

theorem del_del_cons (p q : Weight) (l a b : Letter) (w : W) :
    del p l (del q l (word (a :: b :: w))) =
      cons a (del p a (del q a (word (b :: w)))) +
        (p a l - p a b) • del q a (word (b :: w)) +
        (q a l - q a b) • del p a (word (b :: w)) +
        (corner p q l a b + corner q p (head w) a b) • word w := by
  rw [del_cons, del_cons, map_add, map_add, map_zsmul]
  simp only [map_add, map_zsmul, cons_word, del_cons_cons, head_cons, del_cons, corner]
  module

theorem del_commute (h : ∀ l a b, corner p q l a b = corner q p l a b)
    (l : Letter) (P : Poly) :
    del p l (del q l P) = del q l (del p l P) := by
  induction P using poly_induction with
  | zero => simp
  | add _ _ hp hq => simp only [map_add, hp, hq]
  | neg _ hp => simp only [map_neg, hp]
  | word w =>
    induction w generalizing l with
    | nil => simp
    | cons a w ih =>
      cases w with
      | nil => simp [del_cons]
      | cons b w =>
        rw [del_del_cons, del_del_cons, ih, h l, h (head w)]
        abel

theorem pair_symm (a b i j : Letter) : pair a b i j = pair a b j i := by
  simp [pair, and_comm, or_comm]

private theorem pair_corner_aux {i j : Letter}
    (hs : ∀ x y, q x y = q y x)
    (h : ∀ k, k ≠ i → k ≠ j → q k i = q k j)
    (l a b : Letter) :
    corner (pair i j) q l a b = corner q (pair i j) l a b := by
  unfold corner
  by_cases e : a = b
  · subst b; exact mul_comm ..
  by_cases e' : a = l
  · subst l; simp
  by_cases e'' : b = l
  · subst l; simp
  rw [hs b a, pair_symm _ _ b a]
  have kill (k x y : Letter) (kx : k ≠ x) (ky : k ≠ y) :
      pair i j x y * (q k y - q k x) = 0 := by
    unfold pair
    split
    · next he =>
        rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · rw [h _ kx ky, sub_self, mul_zero]
        · rw [h _ ky kx, sub_self, mul_zero]
    · rw [zero_mul]
  have h₁ := kill a b l e e'
  have h₂ := kill b a l (Ne.symm e) e''
  have h₃ := kill l a b (Ne.symm e') (Ne.symm e'')
  rw [hs b a] at h₂
  rw [hs l b, hs l a] at h₃
  linear_combination h₁ - h₂ + h₃

theorem D_triangle (i j k : Letter) (P : Poly) :
    D i j (D k i P + D k j P) = D k i (D i j P) + D k j (D i j P) := by
  unfold D
  rw [← del_add, ← del_add]
  apply del_commute
  refine pair_corner_aux (fun a b => ?_) (fun l h₁ h₂ => ?_)
  · simp only [Pi.add_apply]
    rw [pair_symm _ _ a b, pair_symm _ _ a b]
  · by_cases i = j
    · subst j; rfl
    · rename_i h
      simp [pair, h, Ne.symm h, h₁, h₂]

theorem D_disjoint {i j k l : Letter} (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (P : Poly) :
    D i j (D k l P) = D k l (D i j P) := by
  apply del_commute
  refine pair_corner_aux (pair_symm _ _) ?_
  simp [pair, ik, il, jk, jl]

/-! ## Kernel

Fix an axis label (X or Y in applications). The kernel imposes that the
projection is even, and likewise after any succession of deletions using
pairs through the axis. -/

def level (a : Letter) : ℕ → AddSubgroup Poly
  | 0 => ⊤
  | n+1 =>
    let G := level a n
    { carrier := {P | Even (proj P) ∧ ∀ b, b ≠ a → D a b P ∈ G}
      zero_mem' := ⟨by simp, fun b _ => by rw [map_zero]; exact G.zero_mem⟩
      add_mem' := by
        rintro _ _ ⟨hp,h⟩ ⟨hq,g⟩
        exact ⟨by rw [map_add]; exact hp.add hq,
          fun b ne => by rw [map_add]; exact G.add_mem (h b ne) (g b ne)⟩
      neg_mem' := by
        rintro _ ⟨hp,h⟩
        exact ⟨by rw [map_neg]; exact hp.neg,
          fun b ne => by rw [map_neg]; exact G.neg_mem (h b ne)⟩ }

/-- Test to all orders. -/
def kernel (a : Letter) : AddSubgroup Poly := ⨅ n, level a n

variable {n : ℕ}

theorem level_succ :
    P ∈ level a (n+1) ↔ Even (proj P) ∧ ∀ b, b ≠ a → D a b P ∈ level a n := by
  rw [level]; rfl

theorem level_zero : P ∈ level a 0 := by rw [level]; trivial

theorem mem_kernel : P ∈ kernel a ↔ ∀ n, P ∈ level a n :=
  AddSubgroup.mem_iInf

theorem kernel_proj (h : P ∈ kernel a) : Even (proj P) :=
  (level_succ.mp (mem_kernel.mp h 1)).1

theorem kernel_D (h : P ∈ kernel a) (hne : b ≠ a) : D a b P ∈ kernel a :=
  mem_kernel.mpr fun n => (level_succ.mp (mem_kernel.mp h (n+1))).2 b hne

theorem kernel_intro (hp : Even (proj P)) (h : ∀ b, b ≠ a → D a b P ∈ kernel a) :
    P ∈ kernel a := by
  refine mem_kernel.mpr ?_
  rintro (_|n)
  · exact level_zero
  · exact level_succ.mpr ⟨hp, fun b ne => mem_kernel.mp (h b ne) n⟩

theorem level_of_even (hp : Even P) : P ∈ level a n := by
  induction n generalizing P with
  | zero => exact level_zero
  | succ n ih => exact level_succ.mpr ⟨hp.map _, fun b _ => ih (hp.map _)⟩

private theorem kernel_overlap {i j : Letter} (hi : i ≠ a) (hj : j ≠ a)
    (h : P ∈ kernel a) (ih : D i j (D a i P) ∈ level a n) :
    D a i (D i j P) ∈ level a n := by
  have he := D_triangle a i j P
  rw [D_comm j a, D_comm j i, map_add] at he
  rw [eq_sub_of_add_eq' he]
  exact (level a n).sub_mem ((level a n).add_mem
    (mem_kernel.mp (kernel_D (kernel_D h hi) hj) n) ih)
    (mem_kernel.mp (kernel_D (kernel_D h hj) hi) n)

private theorem kernel_other {i j : Letter} (hi : i ≠ a) (hj : j ≠ a)
    (hp : ∀ P, P ∈ kernel a → Even (proj (D i j P))) (h : P ∈ kernel a) :
    D i j P ∈ kernel a := by
  refine mem_kernel.mpr fun m => ?_
  induction m generalizing P with
  | zero => exact level_zero
  | succ n ih =>
    refine level_succ.mpr ⟨hp P h, fun k hk => ?_⟩
    have hind := ih (kernel_D h hk)
    by_cases hki : k = i
    · subst k; exact kernel_overlap hi hj h hind
    by_cases hkj : k = j
    · subst k
      rw [D_comm i j] at hind ⊢
      exact kernel_overlap hj hi h hind
    rw [D_disjoint hi.symm hj.symm hki hkj]
    exact hind

private theorem kernel_exchange (hab : a = X ∧ b = Y ∨ a = Y ∧ b = X) :
    kernel a ≤ kernel b := by
  have hb : b ≠ a := by rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  have aux (i : ℕ) (P) (h : P ∈ kernel a) : D b (Z i) P ∈ kernel a := by
    have hi : Z i ≠ a := by rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
    refine kernel_other hb hi ?_ h
    intro Q hQ
    have e : proj (D b (Z i) Q) + proj (D a (Z i) Q) = 0 := by
      rw [← map_add, D, D, ← del_add]
      exact proj_del_zero (fun c => by
        rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [pair]) Q
    rw [eq_neg_of_add_eq_zero_left e]
    exact (kernel_proj (kernel_D hQ hi)).neg
  intro P h
  refine mem_kernel.mpr fun m => ?_
  induction m generalizing P with
  | zero => exact level_zero
  | succ n ih =>
    refine level_succ.mpr ⟨kernel_proj h, fun k hk => ih ?_⟩
    by_cases e : k = a
    · rw [e, D_comm]
      exact kernel_D h hb
    have : ∃ i, k = Z i := by
      rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      cases k <;> first | contradiction | exact ⟨_,rfl⟩
    obtain ⟨i,rfl⟩ := this
    exact aux i P h

theorem kernel_eq : kernel X = kernel Y :=
  le_antisymm (kernel_exchange (.inl ⟨rfl,rfl⟩)) (kernel_exchange (.inr ⟨rfl,rfl⟩))

/-! ## Doubling

Insert X before each letter. We verify that the kernel test survives
doubling (on legal inputs). The local congruence is Hirose's Lemma 10
[cf. (4.2)], here derived by a corner computation.
-/

def twice : W → W
  | [] => []
  | a :: w => X :: a :: twice w

@[simp] theorem length_twice (w : W) : (twice w).length = 2 * w.length := by
  induction w <;> simp [twice, *, Nat.mul_add]

@[simp] theorem head_twice (w : W) : head (twice w) = X := by cases w <;> rfl

@[simp] theorem twice_nil : twice w = [] ↔ w = [] := by cases w <;> simp [twice]

@[simp] theorem twice_pure (w : W) : IsPure (twice w) ↔ IsPure w := by
  have pure (a : Letter) (v : W) : IsPure (a :: v) ↔ (∀ i, Z i ≠ a) ∧ IsPure v := by
    simp [IsPure, forall_and]
  induction w with
  | nil => rfl
  | cons => simp [twice, *]

theorem Legal.twice_legal (h : Legal w) : Legal (twice w) := by
  refine ⟨?_, by cases w <;> simp [twice]⟩
  suffices EndOK (twice w) ↔ EndOK w from this.mpr h.ok
  clear h
  induction w with
  | nil => rfl
  | cons => simp [twice, endOK_cons, *]

def doubleOp : Poly →+ Poly := extend fun w => word (twice w)

@[simp] theorem double_word (w : W) : doubleOp (word w) = word (twice w) :=
  extend_word ..

theorem On.double_legal (h : On Legal P) : On Legal (doubleOp P) :=
  h.map fun w hw => by rw [double_word]; exact .single hw.twice_legal

theorem double_cons (a : Letter) (P : Poly) :
    doubleOp (cons a P) = cons X (cons a (doubleOp P)) := by
  induction P using poly_induction <;> simp [*, twice]

theorem double_proj (P : Poly) :
    proj (doubleOp P) = doubleOp (proj P) := by
  induction P using poly_induction with
  | word w =>
    by_cases h : IsPure w
    · rw [double_word, h.proj_eq, double_word]; exact ((twice_pure w).mpr h).proj_eq
    · rw [double_word, proj_eq_zero h, map_zero]
      exact proj_eq_zero (by simpa using h)
  | _ => simp [*]

private theorem del_twice_zero (i : ℕ) (l : Letter) (w : W) :
    del (pair Y (Z i)) l (word (twice w)) = 0 := by
  induction w generalizing l with
  | nil => exact del_nil ..
  | cons a w ih =>
    rw [twice, del_cons, del_cons, ih, head_twice, sub_self]
    simp [pair]

theorem D_double_zero (i : ℕ) (P : Poly) :
    D Y (Z i) (doubleOp P) = 0 := by
  induction P using poly_induction with
  | word w => rw [double_word]; exact del_twice_zero ..
  | _ => simp [*]

private theorem cons_inner (p q : Weight) (a : Letter) (w : W) :
    cons X (del p X (del q X (word (a :: twice w)))) =
      cons X (cons a (del p a (del q a (word (twice w))))) +
        corner p q (head w) X a • word (twice w) := by
  cases w with
  | nil =>
    simp [twice, del_cons, corner]
  | cons b w =>
    rw [twice, del_del_cons]
    simp [corner, mul_comm]

/-- Off-diagonal this is the pair weight; we adjust one diagonal value. -/
private def adjusted (i : Letter) : Weight :=
  fun a b => pair Y i a (if a = Y ∧ b = Y then X else b)

private theorem corner_adjusted (i : Letter) (l a : Letter) :
    corner (pair Y i) (pair Y X) l X a =
      (if a = Y then adjusted i a X - adjusted i a l
        else adjusted i a l - adjusted i a X) := by
  by_cases ha : a = Y <;> by_cases hl : l = Y <;>
    simp [corner, ha, hl, adjusted, pair]

private theorem even_cross {i : Letter} (hi : i ≠ Y) (l a : Letter) (w : W) :
    Even ((pair Y i X l - pair Y i X a) • del (pair Y X) X (word (a :: twice w)) +
      (pair Y X X l - pair Y X X a) • del (pair Y i) X (word (a :: twice w))) := by
  cases i with
  | Y => contradiction
  | X => exact ⟨_, rfl⟩
  | Z i =>
    rw [del_cons (pair Y (Z i)), del_twice_zero, head_twice, sub_self]
    simp [pair]

private theorem even_corner (i l a b : Letter) :
    Even (corner (pair Y i) (pair Y X) l X a +
      corner (pair Y i) (pair Y X) b X a -
      (adjusted i a l - adjusted i a b)) := by
  rw [corner_adjusted, corner_adjusted]
  split
  · exact ⟨adjusted i a X - adjusted i a l, by ring⟩
  · exact ⟨adjusted i a b - adjusted i a X, by ring⟩

private theorem double_seq {i : Letter} (hi : i ≠ Y) (l : Letter) (w : W) :
    Even (del (pair Y i) l (del (pair Y X) l (word (twice w))) -
      doubleOp (del (adjusted i) l (word w))) := by
  induction w generalizing l with
  | nil => simp [twice]
  | cons a w ih =>
    rw [twice, del_del_cons, cons_inner, head_twice]
    rw [del_cons (adjusted i), map_add, double_cons, map_zsmul, double_word,
      show corner (pair Y X) (pair Y i) X X a = 0 by simp [corner], add_zero]
    have hsmul {k : ℤ} (hk : Even k) : Even (k • word (twice w)) := by
      obtain ⟨_, rfl⟩ := hk
      exact ⟨_, add_smul ..⟩
    have even_of {A B : Poly} (h : Even B) (he : A = B) : Even A := he.symm ▸ h
    refine even_of (((((ih a).map (cons a)).map (cons X)).add (even_cross hi l a w)).add
      (hsmul (even_corner i l a (head w)))) ?_
    simp only [map_sub, sub_smul, add_smul]
    abel

theorem On.double_twice {i : Letter} (hi : i ≠ Y) (h : On Legal P) :
    Even (D Y i (D Y X (doubleOp P)) - doubleOp (D Y i P)) := by
  have hc : D Y i P = del (adjusted i) Y P :=
    h.del_congr (by
      intro a b hab
      have h' : ¬ (a = Y ∧ b = Y) := fun he => hab (he.1.trans he.2.symm)
      rw [adjusted, ite_eq_right h'])
  rw [hc]
  clear hc h
  induction P using poly_induction with
  | zero => simp
  | word w => rw [double_word]; exact double_seq hi Y w
  | add _ _ h g =>
    simp only [map_add]
    rw [add_sub_add_comm]
    exact h.add g
  | neg _ h =>
    simp only [map_neg, neg_sub_neg]
    simpa only [neg_sub] using h.neg

/-- Doubling preserves the kernel (on legal polynomials). -/
theorem kernel_double (h : On Legal P) (hk : P ∈ kernel Y) :
    doubleOp P ∈ kernel Y := by
  refine mem_kernel.mpr fun n => ?_
  suffices doubleOp P ∈ level Y n ∧ D Y X (doubleOp P) ∈ level Y n from this.1
  induction n generalizing P with
  | zero => exact ⟨level_zero, level_zero⟩
  | succ n ih =>
    constructor
    · refine level_succ.mpr ⟨?_, fun i hi => ?_⟩
      · rw [double_proj]; exact (kernel_proj hk).map _
      · cases i with
        | Y => contradiction
        | X => exact (ih h hk).2
        | Z i => rw [D_double_zero]; exact (level Y n).zero_mem
    · refine level_succ.mpr ⟨?_, fun i hi => ?_⟩
      · rw [h.double_legal.proj_YX]; exact Even.zero
      · rw [← sub_add_cancel (D Y i (D Y X (doubleOp P))) (doubleOp (D Y i P))]
        exact (level Y n).add_mem (level_of_even (h.double_twice hi))
          (ih (h.del_legal _) (kernel_D hk hi)).1

end Confluence

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
