module

public import OAI.NumberTheory.Langlands.LatticeModifications.Arrangement.Profile

/-!
# The positions shared by two adjacent orders

Two vertices meet if positive-leg prefixes represent the same set; we use list
permutation as in quake compatibility. For adjacent exchange this relation is
the graph of "same index value", excluding precisely the middle vertex value.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange

variable {n : ℕ} {E I : Type} {a b : Arrangement n E I} {i j k : I}

variable (a) in
abbrev pos (i : I) : a.profile.Leg := a.legEquiv.symm i

variable (a) in
abbrev src (i : I) : a.profile.Vertex := (pos a i).castSucc

variable (a) in
abbrev dst (i : I) : a.profile.Vertex := (pos a i).succ

variable (a b) in
def Meets (u : a.profile.Vertex) (v : b.profile.Vertex) : Prop :=
  (a.order.take u.val).Perm (b.order.take v.val)

variable (a b) in
def Plain : Prop := a.order = b.order

variable (a b) in
def Flip (i j : I) : Prop :=
  ∃ l r, a.order = l ++ i :: j :: r ∧ b.order = l ++ j :: i :: r

lemma at_length (u : a.profile.Vertex) : u.val ≤ a.order.length := by
  rw [← a.length_profile]
  exact Nat.lt_succ_iff.mp u.isLt

variable {u : a.profile.Vertex} {v : b.profile.Vertex}

lemma Meets.symm (h : Meets a b u v) : Meets b a v u := List.Perm.symm h

lemma Meets.val (h : Meets a b u v) : u.val = v.val := by
  have e := List.Perm.length_eq h
  rwa [List.length_take, List.length_take, min_eq_left (at_length u),
    min_eq_left (at_length v)] at e

lemma meets_zero : Meets a b 0 0 := List.Perm.refl _

lemma meets_last : Meets a b (Fin.last _) (Fin.last _) := by
  unfold Meets
  rw [Fin.val_last, Fin.val_last, a.length_profile, b.length_profile, List.take_length,
    List.take_length]
  exact (List.perm_ext_iff_of_nodup a.nodup b.nodup).mpr fun i => iff_of_true (a.mem i) (b.mem i)

lemma length_same (a b : Arrangement n E I) :
    a.profile.word.length = b.profile.word.length :=
  (meets_last (a := a) (b := b)).val

def peer (a b : Arrangement n E I) : a.profile.Vertex ≃ b.profile.Vertex :=
  finCongr (congrArg Nat.succ (length_same a b))

lemma peer_val (a b : Arrangement n E I) (u) : (peer a b u).val = u.val := rfl

lemma pos_val [BEq I] [LawfulBEq I] (a : Arrangement n E I) (i) :
    (pos a i).val = a.order.idxOf i := by
  obtain ⟨k, rfl⟩ := a.legEquiv.surjective i
  rw [pos, a.legEquiv.symm_apply_apply, a.legEquiv_apply, List.get_idxOf a.nodup]; rfl

lemma mem_take (a : Arrangement n E I) {m : ℕ} :
    i ∈ a.order.take m ↔ (pos a i).val < m := by
  classical
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [pos_val]
    change a.order.idxOf (a.order.get ⟨k, (lt_min_iff.mp hk).2⟩) < m
    rw [List.get_idxOf a.nodup]
    exact (lt_min_iff.mp hk).1
  · intro hk
    refine ⟨_, lt_min hk (by rw [← a.length_profile]; exact (pos a i).isLt), ?_⟩
    exact a.legEquiv.apply_symm_apply i

lemma meets_iff :
    Meets a b u v ↔ ∀ i, (pos a i).val < u.val ↔ (pos b i).val < v.val := by
  unfold Meets
  rw [List.perm_ext_iff_of_nodup a.nodup.take b.nodup.take]
  simp only [mem_take]

lemma pos_split {l r : List I} (e : a.order = l ++ i :: r) :
    (pos a i).val = l.length := by
  classical
  have hn := a.nodup
  rw [e, List.nodup_append] at hn
  have h : i ∉ l := fun hn' => hn.2.2 i hn' i (by simp) rfl
  rw [pos_val, e, List.idxOf_append, ite_eq_right h]
  simp

namespace Plain

variable (h : Plain a b)
include h

lemma symm : Plain b a := Eq.symm h

lemma pos_same (i) : (pos a i).val = (pos b i).val := by
  classical
  rw [pos_val, pos_val, show a.order = b.order from h]

lemma meets : Meets a b u v ↔ u.val = v.val :=
  ⟨Meets.val, fun e => meets_iff.mpr fun i => by rw [h.pos_same, e]⟩

lemma inbound (k) : Meets a b (src a k) (src b k) := h.meets.mpr (h.pos_same k)

lemma outbound (k) : Meets a b (dst a k) (dst b k) :=
  h.meets.mpr (congrArg Nat.succ (h.pos_same k))

end Plain

namespace Flip

variable (h : Flip a b i j)
include h

lemma symm : Flip b a j i := by
  obtain ⟨l, r, e, f⟩ := h
  exact ⟨l, r, f, e⟩

lemma succ : (pos a j).val = (pos a i).val + 1 := by
  obtain ⟨l, r, e, _⟩ := h
  have d : a.order = (l ++ [i]) ++ j :: r := by simp [e]
  rw [pos_split d, pos_split e, List.length_append]
  rfl

lemma ne : i ≠ j := by
  rintro rfl
  exact (Nat.ne_of_lt (Nat.lt_succ_self _)) h.succ

lemma middle : dst a i = src a j := Fin.ext h.succ.symm

lemma start : (pos a i).val = (pos b j).val := by
  obtain ⟨l, r, e, f⟩ := h
  rw [pos_split e, pos_split f]

lemma finish : (pos a j).val = (pos b i).val := by
  rw [h.succ, h.symm.succ, h.start]

lemma pos_same (hi : k ≠ i) (hj : k ≠ j) :
    (pos a k).val = (pos b k).val := by
  classical
  obtain ⟨l, r, e, f⟩ := h
  rw [pos_val, pos_val, e, f, List.idxOf_append, List.idxOf_append]
  simp [hi.symm, hj.symm]

lemma meets : Meets a b u v ↔ u.val = v.val ∧ u ≠ dst a i := by
  have a₀ := h.succ
  have b₀ := h.symm.succ
  have c := h.start
  rw [Ne, Fin.ext_iff]
  change Meets _ _ _ _ ↔ _ ∧ ¬u.val = (pos a i).val + 1
  constructor
  · intro e
    have d := meets_iff.mp e i
    have f := e.val
    omega
  · rintro ⟨e, f⟩
    apply meets_iff.mpr; intro k
    by_cases hi : k = i
    · rw [hi]; omega
    by_cases hj : k = j
    · rw [hj]; omega
    rw [h.pos_same hi hj, e]

lemma first : Meets a b (src a i) (src b j) :=
  h.meets.mpr ⟨h.start, fun e => (Nat.ne_of_lt (Nat.lt_succ_self _)) (congrArg Fin.val e)⟩

lemma last : Meets a b (dst a j) (dst b i) :=
  h.meets.mpr ⟨congrArg Nat.succ h.finish, by
    rw [h.middle]
    intro e; exact (Nat.succ_ne_self _) (congrArg Fin.val e)⟩

lemma inbound (hi : k ≠ i) (hj : k ≠ j) : Meets a b (src a k) (src b k) :=
  h.meets.mpr ⟨h.pos_same hi hj, by
    rw [h.middle]
    intro e; exact hj (a.legEquiv.symm.injective (Fin.castSucc_inj.mp e))⟩

lemma outbound (hi : k ≠ i) (hj : k ≠ j) : Meets a b (dst a k) (dst b k) :=
  h.meets.mpr ⟨congrArg Nat.succ (h.pos_same hi hj),
    fun e => hi (a.legEquiv.symm.injective (Fin.succ_inj.mp e))⟩

end Flip

lemma Flip.no_plain (h : Flip a b i j) : ¬Plain a b := by
  intro p
  have e : Meets a b (dst a i) (dst b j) := p.meets.mpr (congrArg Nat.succ h.start)
  exact (h.meets.mp e).2 rfl

lemma Flip.unique {i' j' : I} (h : Flip a b i j) (h' : Flip a b i' j') : i = i' ∧ j = j' := by
  suffices e : dst a i = dst a i' by
    constructor
    · exact a.legEquiv.symm.injective (Fin.succ_inj.mp e)
    rw [h.middle, h'.middle] at e
    exact a.legEquiv.symm.injective (Fin.castSucc_inj.mp e)
  by_contra f
  have e : Meets a b (dst a i) (dst b j) :=
    h'.meets.mpr ⟨congrArg Nat.succ h.start, f⟩
  exact (h.meets.mp e).2 rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange
