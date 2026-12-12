module

public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Deletion

/-!
# Combinatorial part of the confluence reduction

Based on Minoru Hirose, *Confluence relations, Hoffman basis over
ℤ_(2), and the Deligne–Drinfeld conjecture*, arXiv:2610.23719.
We streamline some of the induction and keep track of an extra
safety property so as to require only a simple case of analytic
confluence.

* Under the kernel congruence, words without Y can be replaced
  with polynomials without X.
* After doubling, this means inputs with all block lengths even
  reduce to combinations of alternating words.
* To treat an odd block, we need to delete a letter. This works
  up to an error term pushing the odd block further along. The
  colors of Z let us do it locally. An invariant ensures that
  even through these deletions, any Y is preceded (somewhere)
  by X; this crucial property ('safety') will be needed for
  merger.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

namespace Confluence

open Letter
variable {w : W} {a b : Letter} {P Q : Poly} {n : ℕ}

/-! ## Finite alphabets -/

def Uses (s : Finset Letter) (w : W) : Prop := ∀ a ∈ w, a ∈ s

theorem finite_alphabet (P : Poly) :
    ∃ s, X ∈ s ∧ Y ∈ s ∧ On (Uses s) P := by
  refine ⟨insert X (insert Y (P.support.biUnion List.toFinset)), by simp, by simp, ?_⟩
  intro w hw a ha
  simp only [Finset.mem_insert, Finset.mem_biUnion]
  exact .inr (.inr ⟨w,Finsupp.mem_support_iff.mpr hw, List.mem_toFinset.mpr ha⟩)

theorem del_congr_word {S : Letter → Prop} {p q : Weight} (hx : S X)
    (hp : ∀ a b, S a → S b → p a b = q a b)
    {l : Letter} (hl : S l) (hw : ∀ a ∈ w, S a) :
    del p l (word w) = del q l (word w) := by
  induction w generalizing l with
  | nil => simp
  | cons a w ih =>
    have ha := hw a (by simp)
    rw [del_cons, del_cons, ih ha (fun _ hb => hw _ (List.mem_cons_of_mem a hb)),
      hp _ _ ha hl, hp _ _ ha]
    cases w
    · exact hx
    · exact hw _ (by simp)

theorem On.del_congr_alphabet {s : Finset Letter} {p q : Weight}
    (h : On (Uses s) P) (hx : X ∈ s) (hy : Y ∈ s)
    (hp : ∀ a b, a ∈ s → b ∈ s → p a b = q a b) :
    del p Y P = del q Y P :=
  h.induct (by simp) (fun _ => del_congr_word hx hp hy)
    (fun _ _ h g => by rw [map_add,map_add,h,g])
    (fun _ h => by rw [map_neg,map_neg,h])

theorem del_zero (l : Letter) (P : Poly) : del 0 l P = 0 := by
  simpa using del_add 0 0 l P

theorem On.D_zero {s : Finset Letter} (h : On (Uses s) P)
    (hx : X ∈ s) (hy : Y ∈ s) (hb : b ∉ s) (a : Letter) :
    D a b P = 0 := by
  rw [D, h.del_congr_alphabet hx hy (q := 0), del_zero]
  intro i j hi hj
  simp [pair, show i ≠ b from fun e => hb (e ▸ hi), show j ≠ b from fun e => hb (e ▸ hj)]

theorem del_missing {p : Weight} (hp : ∀ i j, i ≠ b → j ≠ b → p i j = 0)
    (hx : X ≠ b) (hw : b ∉ a :: w) (l : Letter) :
    del p l (word (a :: w)) = p a l • word w := by
  simp only [List.mem_cons, not_or] at hw
  rw [del_cons, del_congr_word (q := 0) hx hp (Ne.symm hw.1)
    (fun _ hi e => hw.2 (e ▸ hi)), del_zero, hp _ (head w) (Ne.symm hw.1)]
  · simp
  · cases w
    · exact hx
    · exact fun e => hw.2 (List.mem_cons.mpr (.inl e.symm))

/-! ## Axis change -/

structure Face (a : Letter) (n : ℕ) (w : W) : Prop where
  legal : Legal w
  len : w.length = n
  avoid : a ∉ w

theorem Cut.face {p : Weight} {v : W} (h : Cut p Y w v) (hw : Face a (n+1) w) :
    Face a n v :=
  ⟨h.legal hw.legal, Nat.succ.inj (h.length.symm.trans hw.len),
    fun hm => hw.avoid (h.sublist.subset hm)⟩

theorem On.face_X_proj (h : On (Face X (n+1)) P) : proj P = 0 := by
  refine (h.mono ?_).proj_zero
  rintro (_ | ⟨a,w⟩) hw hp
  · simpa using hw.len
  · rcases hp.base (List.mem_cons_self (a := a)) with rfl|rfl
    · exact hw.avoid (by simp)
    · exact hw.legal.first rfl

theorem On.face_Y_proj (h : On (Face Y (n+1)) P) : proj P = 0 := by
  refine (h.mono ?_).proj_zero
  intro w hw hp
  cases w using List.reverseRecOn with
  | nil => simpa using hw.len
  | append_singleton w a =>
    rcases hp.base (a := a) (by simp) with rfl|rfl
    · exact hw.legal.ok (by simp)
    · exact hw.avoid (by simp)

def antid (a : Letter) : Poly →+ Poly := extend fun w => - word (w ++ [a])

@[simp] theorem antid_word (a : Letter) (w : W) :
    antid a (word w) = -word (w ++ [a]) := extend_word ..

theorem On.antid_face (h : On (Face X (n+1)) P) (ha : a ≠ X) :
    On (Face X (n+2)) (antid a P) := by
  refine h.map fun w hw => ?_
  rw [antid_word]
  refine On.neg (.single ⟨⟨by simpa [EndOK], ?_⟩, by simp [hw.len],
    by simp [hw.avoid, ha.symm]⟩)
  rw [List.head?_append_of_ne_nil]
  swap; · exact fun e => by simpa [e] using hw.len
  exact hw.legal.first

private theorem del_end (hw : X ∉ w) (ha : a ≠ X) {l : Letter} (hl : l ≠ X)
    (b : Letter) :
    del (pair X b) l (word (w ++ [a])) = if a = b then -word w else 0 := by
  induction w generalizing l with
  | nil =>
    rw [List.nil_append, del_cons]
    by_cases h : a = b
    · subst b; simp [pair, hl, ha]
    · simp [pair, ha, h]
  | cons c w ih =>
    simp at hw
    have hc : c ≠ X := Ne.symm hw.1
    have hn : head (w ++ [a]) ≠ X := by
      cases w
      · exact ha
      · exact fun e => hw.2 (List.mem_cons.mpr (.inl e.symm))
    rw [List.cons_append, del_cons, ih hw.2 hc]
    split <;> simp [pair, hc, hl, hn]

theorem On.D_antid (h : On (Face X n) P) (ha : a ≠ X) (b : Letter) :
    D X b (antid a P) = if a = b then P else 0 := by
  refine h.induct (by simp) ?_ ?_ ?_
  · intro w hw
    rw [antid_word,map_neg,D,del_end hw.avoid ha (by simp)]
    split <;> simp
  · intro _ _ h g; rw [map_add,map_add,h,g]; split <;> simp
  · intro _ h; rw [map_neg,map_neg,h]; split <;> simp

/-- Words without Y can be replaced simultaneously. -/
theorem On.replace (h : On (Face Y n) P) :
    ∃ Q, On (Face X n) Q ∧ P - Q ∈ kernel X := by
  induction n generalizing P with
  | zero =>
    refine ⟨P, h.mono fun w hw => ⟨hw.legal, hw.len, ?_⟩, by simp⟩
    simp [List.length_eq_zero_iff.mp hw.len]
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨P, h.mono fun w hw => ⟨hw.legal, hw.len, ?_⟩, by simp⟩
      obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hw.len
      simpa [EndOK,eq_comm] using hw.legal.ok
    | succ n =>
      choose Q hQ hK using fun a =>
        ih (P := D X a P) (h.map fun w hw => (on_del _ _ w).mono fun _ hc => hc.face hw)
      obtain ⟨s,hx,hy,hs⟩ := finite_alphabet P
      have hout := On.sum fun a (ha : a ∈ s.erase X) => (hQ a).antid_face (Finset.mem_erase.mp ha).1
      refine ⟨_, hout, kernel_intro ?_ ?_⟩
      · rw [map_sub,h.face_Y_proj,hout.face_X_proj,sub_zero]
        exact Even.zero
      intro b hb
      rw [map_sub,map_sum,Finset.sum_congr rfl
        (fun a ha => (hQ a).D_antid (Finset.mem_erase.mp ha).1 b), Finset.sum_ite_eq']
      by_cases hbs : b ∈ s
      · rw [ite_eq_left (Finset.mem_erase.mpr ⟨hb,hbs⟩)]
        exact hK b
      · simp [hbs, hs.D_zero hx hy hbs]

end Confluence

/-- No two consecutive occurrences. -/
abbrev Gap {α : Type*} (a : α) := List.IsChain (fun i j => i = a → j ≠ a)

namespace Confluence

open Letter
variable {a : Letter} {v w : W} {i j n : ℕ} {P Q : Poly}

/-! ## Safety -/

def live (i : ℕ) : Letter → Bool
  | Z j => decide (i ≤ j)
  | _ => false

/-- Every Y is preceded by more X's than live Z's. -/
def Guard (i : ℕ) (w : W) : Prop :=
  ∀ u v : W, w = u ++ Y :: v → u.countP (live i) < u.count X

theorem Guard.mono (h : Guard i w) (hij : i ≤ j) : Guard j w := by
  intro u v e
  refine lt_of_le_of_lt (List.countP_mono_left ?_) (h u v e)
  rintro (_|_|k) _ <;> simp [live]
  omega

theorem Guard.safe (h : Guard i w) : Safe w := by
  induction w with
  | nil => trivial
  | cons a w ih =>
    cases a with
    | X => trivial
    | Y => simpa using h [] w rfl
    | Z j =>
      apply ih
      rintro u v rfl
      have hh := h (Z j :: u) v rfl
      rw [List.countP_cons, List.count_cons_of_ne (by simp)] at hh
      omega

private theorem live_drop (i : ℕ) (w : W) :
    w.countP (live i) = w.countP (live (i+1)) + w.count (Z i) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.countP_cons, List.countP_cons, List.count_cons, ih]
    cases a <;> simp [live]
    split_ifs <;> omega

theorem Cut.guard (hc : Cut (pair X (Z i)) Y w v) (hw : Guard i w) :
    Guard (i+1) v := by
  obtain ⟨x,a,y,rfl,rfl,h⟩ := hc
  intro u z he
  by_cases hin : ∃ t : W, u = x ++ t
  · obtain ⟨t,rfl⟩ := hin
    rw [List.append_assoc,List.append_cancel_left_eq] at he
    subst y
    have hb := hw (x ++ a :: t) z (by simp)
    rw [live_drop] at hb
    have zm : Z i ∈ x ++ a :: t := by
      by_contra hn
      simp at hn
      have hl : prev Y x ≠ Z i := by
        unfold prev
        cases e : x.getLast? with
        | none => simp
        | some => exact fun ee => hn.1 (ee ▸ List.mem_of_getLast? e)
      have hr : head (t ++ Y :: z) ≠ Z i := by
        cases t <;> simp at hn ⊢
        exact Ne.symm hn.2.2.1
      simp [pair,Ne.symm hn.2.1,hl,hr] at h
    have zp := List.count_pos_iff.mpr zm
    simp only [List.countP_append, List.count_append, List.countP_cons, List.count_cons] at hb zp ⊢
    have : (if a == X then 1 else 0) ≤ 1 := by split <;> decide
    omega
  · obtain ⟨t,rfl,he'⟩ := (List.append_eq_append_iff.mp he).resolve_left (by
      rintro ⟨t,ht,-⟩; exact hin ⟨t,ht⟩)
    cases t with
    | nil => exact (hin ⟨[], by simp⟩).elim
    | cons b t =>
      cases he'
      exact hw.mono (Nat.le_succ i) u (t ++ a :: y) (by simp)

theorem guard_twice (w : W) (i : ℕ) : Guard i (twice w) := by
  induction w with
  | nil =>
    intro u v h
    simp [twice] at h
  | cons a w ih =>
    rintro (_|⟨b,(_|⟨c,u⟩)⟩) v h
    · cases h
    · cases h; simp [live]
    obtain ⟨rfl,rfl,e⟩ : X = b ∧ a = c ∧ twice w = u ++ Y :: v := by simpa [twice] using h
    have := ih _ _ e
    rw [List.countP_cons,List.countP_cons,List.count_cons_self,List.count_cons]
    rw [show live i X = false from rfl, ite_eq_right (by decide : ¬false = true)]
    split <;> omega

/-! ## Shape of output -/

structure Good (i n k : ℕ) (w : W) : Prop where
  len : w.length = n
  excess : n ≤ 2 * w.count X + k
  legal : Legal w
  gap : Gap X w
  guard : Guard i w

theorem Cut.gap {p : Weight} (h : Cut p Y w v) (hw : Gap X w) :
    Gap X v := by
  obtain ⟨u,a,t,rfl,rfl,h⟩ := h
  obtain ⟨hu,ht,-⟩ := List.isChain_append.mp hw
  refine hu.append (List.isChain_cons.mp ht).2 ?_
  rintro _ hx _ hy rfl rfl
  simp [prev,head,show _ = _ from hx,show _ = _ from hy] at h

variable {k : ℕ}

theorem Cut.good (hc : Cut (pair X (Z i)) Y w v) (hw : Good i (n+1) k w) :
    Good (i+1) n (k+1) v := by
  refine ⟨Nat.succ.inj (hc.length.symm.trans hw.len), ?_, hc.legal hw.legal,
    hc.gap hw.gap, hc.guard hw.guard⟩
  obtain ⟨u,a,t,rfl,rfl,-⟩ := hc
  have := hw.excess
  simp only [List.count_append,List.count_cons] at this ⊢
  split at this <;> omega

theorem Face.good_twice (h : Face X n w) (i : ℕ) :
    Good i (2*n) 0 (twice w) := by
  refine ⟨by simp [h.len], ?_, h.legal.twice_legal, ?_, guard_twice w i⟩
  · rw [← h.len, add_zero]
    clear h
    induction w with
    | nil => simp
    | cons a w ih =>
      rw [twice,List.count_cons_self,List.count_cons,List.length_cons]
      omega
  · have ha := h.avoid
    clear h
    induction w with
    | nil => exact List.isChain_nil
    | cons a w ih =>
      simp at ha
      rw [twice, Gap, List.isChain_cons, List.isChain_cons]
      exact ⟨by simpa using Ne.symm ha.1, fun _ _ h => (ha.1 h.symm).elim, ih ha.2⟩

def Red (i n k : ℕ) (P : Poly) : Prop :=
  ∃ Q, On (Good i n k) Q ∧ P - Q ∈ kernel X

namespace Red

theorem zero : Red i n k 0 := ⟨0,.zero,by simp⟩

theorem sub (h : Red i n k P) (g : Red i n k Q) : Red i n k (P - Q) := by
  obtain ⟨P',hp,h⟩ := h
  obtain ⟨Q',hq,g⟩ := g
  refine ⟨_,hp.sub hq,?_⟩
  rw [sub_sub_sub_comm]
  exact (kernel X).sub_mem h g

theorem mono {m k' : ℕ} (h : Red i n k P) (hi : i ≤ j) (hn : n = m) (hk : k ≤ k') :
    Red j m k' P := by
  obtain ⟨P',hp,h⟩ := h
  subst m
  exact ⟨P', hp.mono (fun w hw =>
    ⟨hw.len, hw.excess.trans (Nat.add_le_add_left hk _), hw.legal, hw.gap, hw.guard.mono hi⟩), h⟩

theorem cut (h : Red i (n+1) k P) : Red (i+1) n (k+1) (D X (Z i) P) := by
  obtain ⟨P',hp,h⟩ := h
  exact ⟨D X (Z i) P', hp.map (fun w hw => (on_del _ _ w).mono fun _ hc => hc.good hw),
    by rw [← map_sub]; exact kernel_D h (by simp)⟩

end Red

theorem Face.red_twice (h : Face Y n w) (i : ℕ) :
    Red i (2*n) 0 (word (twice w)) := by
  obtain ⟨P,hP,hK⟩ := (On.single h).replace
  refine ⟨doubleOp P,hP.map ?_,?_⟩
  · intro v hv; rw [double_word]; exact .single (hv.good_twice i)
  · rw [kernel_eq, ← double_word, ← map_sub]
    rw [kernel_eq] at hK
    exact kernel_double ((On.single h.legal).sub (hP.mono fun _ hv => hv.legal)) hK

/-! ## Odd-block step -/

/-- When we cut at a specified color, there may be a second term depending
on the next letter. -/
def correction (i : ℕ) (u : W) : W → Poly
  | [] => 0
  | a :: v => word (u ++ X :: (if a = X then Z i else a) :: v)

private theorem cut_local (hw : Z i ∉ w) :
    cons X (del (pair X (Z i)) X (word (Z i :: w))) = correction i [] w := by
  rw [del_cons]
  cases w with
  | nil => simp [correction]
  | cons a w =>
    rw [del_missing (b := Z i) _ (by simp) hw]
    · by_cases ha : a = X
      · subst a; simp [pair,correction]
      · simp [pair,ha,correction]
    · intro j k hj hk; simp [pair,hj,hk]

private theorem cut_raise {u : W} (hu : Z i ∉ u) (hw : Z i ∉ w)
    {l : Letter} (hl : l ≠ Z i) :
    del (pair X (Z i)) l (word (u ++ X :: Z i :: w)) =
      correction i u w - word (u ++ Z i :: w) := by
  induction u generalizing l with
  | nil =>
    rw [List.nil_append, del_cons, cut_local hw]
    simp [pair, hl, sub_eq_add_neg]
  | cons a u ih =>
    simp at hu
    have ha : a ≠ Z i := Ne.symm hu.1
    rw [List.cons_append, del_cons, ih hu.2 ha]
    have hh : head (u ++ X :: Z i :: w) ≠ Z i := by
      cases u
      · simp
      · simp at hu
        exact Ne.symm hu.2.1
    simp [pair,hl,ha,hh]
    cases w <;> simp [correction]

theorem red_raise {u : W} (hu : Z i ∉ u) (hw : Z i ∉ w)
    (h : Red i (n+1) k (word (u ++ X :: Z i :: w)))
    (hc : Red (i+1) n (k+1) (correction i u w)) :
    Red (i+1) n (k+1) (word (u ++ Z i :: w)) := by
  have cut := h.cut
  rw [D,cut_raise hu hw (by simp)] at cut
  simpa using hc.sub cut

/-! ## Coding -/

/-- Block with k copies of X. -/
def block (i k : ℕ) : W := List.replicate k X ++ [Z i]

@[simp] theorem len_block (i k : ℕ) : (block i k).length = k+1 := by simp [block]

def colored : List ℕ → W
  | [] => []
  | k :: s => block s.length (k-1) ++ colored s

def odds (s : List ℕ) : ℕ := (s.map (·%2)).sum

@[simp] theorem odds_nil : odds [] = 0 := rfl

theorem odds_cons (k : ℕ) (s : List ℕ) :
    odds (k :: s) = k % 2 + odds s := rfl

@[simp] theorem odds_reverse (s : List ℕ) : odds s.reverse = odds s := by simp [odds]

variable {s : List ℕ}

theorem map_colored (s : List ℕ) : (colored s).map merge = code s.reverse := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    simp [colored, block, ih, code_append, code_singleton, merge]

theorem colored_legal (s : List ℕ) : Legal (colored s) ∧ Safe (colored s) := by
  have hy : Y ∉ colored s := by induction s <;> simp [colored,block, *]
  have hg : Guard 0 (colored s) := by
    intro u v he
    simp [he] at hy
  refine ⟨⟨endOK_merge.mp ?_, fun h => hy (List.mem_of_mem_head? h)⟩, hg.safe⟩
  rw [map_colored]
  exact code_end _

theorem colored_avoid (hi : s.length ≤ i) : Z i ∉ colored s := by
  induction s with
  | nil => simp [colored]
  | cons k s ih =>
    have ht : s.length < i := hi
    simp [colored,block,ht.ne',ih ht.le]

theorem twice_append (v w : W) : twice (v ++ w) = twice v ++ twice w := by
  induction v <;> simp [twice, *]

theorem twice_block (i k : ℕ) : twice (block i k) = block i (2*k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show block i (k+1) = X :: block i k from rfl, twice, ih,
      show 2*(k+1)+1 = 2*k+1+1+1 by omega]
    rfl

/-- Already processed prefix. -/
structure Start (i : ℕ) (w : W) : Prop where
  base : ∃ v, w = twice v ∧ Face Y v.length v
  avoid : ∀ j < i, Z j ∉ w

theorem Start.nil (i : ℕ) : Start i [] :=
  ⟨⟨[],rfl,legal_nil,rfl,by simp⟩, by simp⟩

theorem Start.more (h : Start i w) (hj : j ≤ i) (hk : (k+1)%2 = 0) :
    Start j (w ++ block j k) := by
  constructor
  · obtain ⟨v,rfl,hv⟩ := h.base
    have hy : Y ∉ v ++ block j (k/2) := by simp [block,hv.avoid]
    exact ⟨_,by rw [twice_append,twice_block,show 2*(k/2)+1 = k by omega],
      ⟨by simp [EndOK,block],fun e => hy (List.mem_of_mem_head? e)⟩,rfl,hy⟩
  · intro l hl; simp [h.avoid l (hl.trans_le hj),block,hl.ne]

/-! ## Reduction -/

/-- Induct on the number of unprocessed blocks. -/
theorem Start.reduce (h : Start s.length w) (hs : ∀ k ∈ s, 0 < k) :
    Red s.length (w.length + s.sum) (odds s) (word (w ++ colored s)) := by
  induction s using (measure List.length).wf.induction generalizing w with
  | h s ih =>
    cases s with
    | nil =>
      obtain ⟨v,rfl,hv⟩ := h.base
      simpa [colored] using hv.red_twice 0
    | cons k s =>
      simp +contextual at hs
      obtain ⟨hk,hs⟩ := hs
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [List.length_cons] at h ⊢
      rw [odds_cons,List.sum_cons,colored,Nat.succ_sub_one]
      have absorb (l : ℕ) (hl : (l+1)%2=0)
          (t : List ℕ) (lt : t.length ≤ s.length) (ht : ∀ k ∈ t, 0 < k) :
          Red t.length (w.length + (l+1+t.sum)) (odds t)
            (word ((w ++ List.replicate l X) ++ Z t.length :: colored t)) := by
        simpa [block,Nat.add_assoc] using ih t (Nat.lt_succ_of_le lt)
          (h.more (lt.trans (Nat.le_succ _)) hl) ht
      rw [block,List.append_assoc, ← List.append_assoc w]
      by_cases he : (k+1)%2=0
      · exact (absorb k he s le_rfl hs).mono (by omega) rfl (by omega)
      have he' : (k+1+1)%2=0 := by omega
      specialize absorb _ he'
      simp only [List.replicate_succ',List.append_assoc,List.cons_append,List.nil_append] at absorb
      rw [show _ % 2 + odds s = odds s + 1 by omega]
      refine red_raise ?_ (colored_avoid le_rfl) ?_ ?_
      · simp [h.avoid s.length (by omega)]
      · rw [List.append_assoc]
        exact (absorb s le_rfl hs).mono le_rfl (by omega) le_rfl
      cases s with
      | nil => exact Red.zero
      | cons l s =>
        simp at hs
        rw [List.sum_cons,List.length_cons,odds_cons]
        match l with
        | 0 => omega
        | 1 =>
          simp [colored,block,correction]
          exact (absorb s (by simp) hs.2).mono (by omega) (by omega) (by omega)
        | m+2 =>
          rw [colored,show block s.length (m+2-1) = X :: block s.length m by rfl]
          simp [correction]
          exact (absorb ((m+1) :: s) le_rfl (by simpa using hs.2)).mono (by simp)
            (by rw [List.sum_cons]; omega) (by rw [odds_cons]; omega)

/-- Combinatorial reduction for any (positively indexed) word. -/
theorem reduction (hs : ∀ k ∈ s, 0 < k) :
    ∃ w : W, w.map merge = code s ∧ w.length = s.sum ∧ Legal w ∧ Safe w ∧
      ∃ P, On (Good s.length s.sum (odds s)) P ∧ word w - P ∈ kernel Y := by
  have hm : (colored s.reverse).map merge = code s := by simp [map_colored]
  refine ⟨_, hm, ?_, (colored_legal _).1, (colored_legal _).2, ?_⟩
  · simpa [code_length hs] using congrArg List.length hm
  rw [← kernel_eq]
  simpa [Red] using (Start.nil _).reduce (s := s.reverse) (by simpa using hs)

end Confluence

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
