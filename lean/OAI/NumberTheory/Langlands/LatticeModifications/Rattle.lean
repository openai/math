module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

/-!
# Indexing an adjacent exchange (rattle)

At most one swap per slot. Named steps x, y; original side sees x then y.
The target profile changes only the word; the second target after taking
the symmetric rattle is definitionally the original.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

/-- Which two steps to switch (even if same Step). -/
@[ext] structure TipData (n : ℕ) (E : Type) where
  pre : List (Step n E)
  post : List (Step n E)
  x : Step n E
  y : Step n E
  rx : x.rank = 1
  ry : y.rank = 1

variable {n : ℕ} {E : Type}

@[simps] def TipData.symm (a : TipData n E) : TipData n E :=
  ⟨a.pre,a.post,a.y,a.x,a.ry,a.rx⟩

@[simp] lemma TipData.symm_symm (a : TipData n E) : a.symm.symm = a := rfl

namespace Profile

@[ext] structure Tip (P : Profile n E) where
  dstWord : List (Step n E)
  info : Option (TipData n E)
  plain : info = none → dstWord = P.word
  src {a} : info = some a → P.word = a.pre ++ a.x::a.y::a.post
  tgt {a} : info = some a → dstWord = a.pre ++ a.y::a.x::a.post

namespace Tip
variable {P : Profile n E} (t : P.Tip) {a : TipData n E}

abbrev dst : Profile n E := { P with word := t.dstWord }

lemma perm_word : P.word.Perm t.dstWord := by
  cases h : t.info with
  | none => rw [t.plain h]
  | some a =>
    rw [t.src h,t.tgt h]
    exact .append_left _ (.swap ..)

@[instance_reducible] def symm : t.dst.Tip where
  dstWord := P.word
  info := t.info.map TipData.symm
  plain h := (t.plain (by simpa using h)).symm
  src h := by
    obtain ⟨_,he,rfl⟩ := Option.map_eq_some_iff.mp h
    exact t.tgt he
  tgt h := by
    obtain ⟨_,he,rfl⟩ := Option.map_eq_some_iff.mp h
    exact t.src he

lemma symm_some (h : t.info = some a) : t.symm.info = some a.symm := by simp [symm,h]
lemma symm_none (h : t.info = none) : t.symm.info = none := by simp [symm,h]
lemma symm_symm : t.symm.symm = t := by
  refine Tip.ext rfl ?_
  change (t.info.map _).map _ = t.info
  cases t.info <;> rfl

def vertex : P.Vertex ≃ t.dst.Vertex := finCongr (congrArg Nat.succ t.perm_word.length_eq)

def move : Equiv.Perm ℕ :=
  t.info.elim 1 (fun a => Equiv.swap a.pre.length (a.pre.length+1))

lemma move_none (h : t.info = none) : t.move = 1 := by rw [move,h]; rfl
lemma move_some (h : t.info = some a) :
    t.move = Equiv.swap a.pre.length (a.pre.length+1) := by rw [move,h]; rfl

lemma symm_move : t.symm.move = t.move := by
  unfold move
  change (t.info.map _).elim .. = _
  cases t.info <;> rfl

lemma move_move (i) : t.move (t.move i) = i := by
  cases h : t.info with
  | none => rw [t.move_none h]; rfl
  | some a => rw [t.move_some h]; simp

lemma get_move (j : ℕ) :
    t.dstWord[t.move j]? = P.word[j]? := by
  cases h : t.info with
  | none => rw [t.plain h,t.move_none h]; rfl
  | some a =>
    rw [t.src h,t.tgt h,t.move_some h]
    by_cases l : j < a.pre.length
    · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
        List.getElem?_append_left l,List.getElem?_append_left l]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
    match k with
    | 0 => simp
    | 1 => simp
    | _+2 =>
      rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
      simp [List.getElem?_append]

lemma move_lt (j : P.Leg) : t.move j.val < t.dstWord.length := by
  have h := t.get_move j.val
  by_contra! le
  rw [List.getElem?_eq_none le,List.getElem?_eq_getElem j.isLt] at h
  contradiction

def leg : P.Leg ≃ t.dst.Leg where
  toFun j := ⟨_,t.move_lt j⟩
  invFun j := ⟨_,t.symm.move_lt j⟩
  left_inv j := Fin.ext (by change t.symm.move (t.move _) = _; rw [t.symm_move,t.move_move])
  right_inv j := Fin.ext (by change t.move (t.symm.move _) = _; rw [t.symm_move,t.move_move])

lemma symm_leg : t.symm.leg = t.leg.symm := Equiv.ext fun _ => rfl

def panel : P.Panel ≃ t.dst.Panel := Equiv.sumCongr t.leg (Equiv.refl _)
lemma symm_panel : t.symm.panel = t.panel.symm := Equiv.ext fun _ => rfl

lemma word_leg (j) : t.dst.word.get (t.leg j) = P.word.get j :=
  Option.some.inj (by simpa [List.getElem?_eq_getElem,t.move_lt,leg] using t.get_move j.val)

section
variable (h : t.info = some a)
def fst (_h : t.info = some a) : P.Leg :=
  ⟨a.pre.length, by rw [t.src _h]; simp⟩
def snd (_h : t.info = some a) : P.Leg :=
  ⟨a.pre.length+1, by rw [t.src _h]; simp⟩

lemma word_fst : P.word.get (t.fst h) = a.x := by
  suffices P.word[a.pre.length]? = some a.x from
    Option.some.inj ((List.getElem?_eq_getElem (t.fst h).isLt).symm.trans this)
  rw [t.src h]; simp

lemma word_snd : P.word.get (t.snd h) = a.y := by
  suffices P.word[a.pre.length+1]? = some a.y from
    Option.some.inj ((List.getElem?_eq_getElem (t.snd h).isLt).symm.trans this)
  rw [t.src h]; simp

lemma leg_fst : t.leg (t.fst h) = t.symm.snd (t.symm_some h) :=
  Fin.ext (by change t.move a.pre.length = a.pre.length+1; simp [t.move_some h])
lemma leg_snd : t.leg (t.snd h) = t.symm.fst (t.symm_some h) :=
  Fin.ext (by change t.move (a.pre.length+1) = a.pre.length; simp [t.move_some h])
lemma fst_ne_snd : t.fst h ≠ t.snd h :=
  fun e => Nat.ne_of_lt (Nat.lt_succ_self _) (congrArg Fin.val e)
end

/-- Keeps vertex (everything except between steps). -/
def Keeps (j : ℕ) : Prop := ∀ a, t.info = some a → j ≠ a.pre.length+1

lemma keeps_none (h : t.info = none) (j) : t.Keeps j := by simp [Keeps,h]
lemma keeps_some (h : t.info = some a) (j) : t.Keeps j ↔ j ≠ a.pre.length+1 := by simp [Keeps,h]

lemma symm_keeps (j) : t.symm.Keeps j ↔ t.Keeps j := by
  cases h : t.info with
  | none => exact iff_of_true (t.symm.keeps_none (t.symm_none h) j) (t.keeps_none h j)
  | some a => rw [t.keeps_some h,t.symm.keeps_some (t.symm_some h)]; rfl

lemma keeps_zero : t.Keeps 0 := fun _ _ => Nat.zero_ne_add_one _

lemma keeps_last : t.Keeps P.word.length := by
  intro a h
  rw [t.src h]
  simp only [List.length_append,List.length_cons]
  omega

def refl (P : Profile n E) : P.Tip where
  dstWord := P.word
  info := none
  plain _ := rfl
  src := by simp
  tgt := by simp

lemma eq_refl (h : t.info = none) : t = refl P :=
  Tip.ext (t.plain h) h

end Tip
end Profile

namespace Wall.Shape
variable {R : Roster} {S : Shape R}

@[ext] structure Rattle (S : Shape R) where
  tip : ∀ i, (S.profile i).Tip

namespace Rattle
variable (r : S.Rattle) {i : R.I} {a : TipData R.n R.E}

abbrev dst : Shape R :=
  ⟨fun i => (r.tip i).dst, fun i => (S.neutral i).perm (r.tip i).perm_word⟩

@[instance_reducible] def symm : r.dst.Rattle := ⟨fun i => (r.tip i).symm⟩

lemma symm_symm : r.symm.symm = r :=
  Rattle.ext (funext fun i => (r.tip i).symm_symm)

def Active (i : R.I) : Prop := (r.tip i).info.isSome
def Solo (i : R.I) (a : TipData R.n R.E) : Prop :=
  (r.tip i).info = some a ∧ ∀ j, j ≠ i → (r.tip j).info = none

lemma solo_symm (h : r.Solo i a) : r.symm.Solo i a.symm :=
  ⟨(r.tip i).symm_some h.1, fun j hj => (r.tip j).symm_none (h.2 j hj)⟩

def perm : S.Panel ≃ r.dst.Panel := Equiv.sigmaCongrRight (fun i => (r.tip i).panel)
lemma symm_perm : r.symm.perm = r.perm.symm := Equiv.ext fun _ => rfl

def left (h : (r.tip i).info = some a) : S.Panel := ⟨i,.inl ((r.tip i).fst h)⟩
def right (h : (r.tip i).info = some a) : S.Panel := ⟨i,.inl ((r.tip i).snd h)⟩

lemma left_ne_right (h : (r.tip i).info = some a) : r.left h ≠ r.right h := by
  simpa [left,right] using (r.tip i).fst_ne_snd h

lemma perm_left (h : (r.tip i).info = some a) :
    r.perm (r.left h) = r.symm.right ((r.tip i).symm_some h) :=
  congrArg (fun j => (⟨i,.inl j⟩ : r.dst.Panel)) ((r.tip i).leg_fst h)

lemma perm_right (h : (r.tip i).info = some a) :
    r.perm (r.right h) = r.symm.left ((r.tip i).symm_some h) :=
  congrArg (fun j => (⟨i,.inl j⟩ : r.dst.Panel)) ((r.tip i).leg_snd h)
end Rattle
end Wall.Shape

end OAI.NumberTheory.Langlands.LatticeModifications
