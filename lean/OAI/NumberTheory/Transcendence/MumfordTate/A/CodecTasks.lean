module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecFormat
public import OAI.NumberTheory.Transcendence.Eff.StandardCode
public import OAI.NumberTheory.Transcendence.Eff.MatrixDefs

/-!
# Formats and tasks

Bridge lemmas for external algorithms.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Codec

def Format.task (p : Format) : ETask := FIND n, p.accepts n

variable {X : Sort*}

/-- Proving a partial recursive specification by reduction. -/
lemma algorithm (p q : X → Format)
    (h : Can (ALL x, (p x).task ⟶ₑ (q x).task)) : Algorithm p q := by
  let t := INPUT i : ℕ, ALL (x : X) (_ : (p x).accepts i), (q x).task
  have hc : Can t := by
    eff_intro i x hi
    eff_apply h x
    eff_use i
    · eff
    · exact hi
  obtain ⟨f, hf, hs⟩ := (can_input_iff _).mp hc
  refine ⟨_, hf, fun x i hi => ?_⟩
  obtain ⟨o, ho, he⟩ := hs i x hi
  exact ⟨o, Part.eq_some_iff.mp he, ho⟩

lemma admits_iff (p : Format) : p.Admits ↔ Can p.task := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨Part.some n, n, h, rfl⟩
  · rintro ⟨_,n,h,_⟩
    exact ⟨n,h⟩

/-! ### Outer structure -/

lemma task_ext {A B : ETask} (h : ∀ r, Solves A r ↔ Solves B r) : A = B :=
  congrArg ETask.mk (funext fun r => propext (h r))

lemma task_require (p : Prop) (f : Format) :
    (require p f).task = ensureE p f.task := by
  refine task_ext fun r => ?_
  change (∃ n, (p ∧ f.accepts n) ∧ r = Part.some n) ↔ p ∧ ∃ n, f.accepts n ∧ r = Part.some n
  simp [and_assoc]

lemma task_provide (f : X → Format) :
    (provide f).task = (SOME x, (f x).task) := by
  refine task_ext fun r => ?_
  constructor
  · rintro ⟨n,⟨x,h⟩,e⟩; exact ⟨x,n,h,e⟩
  · rintro ⟨x,n,h,e⟩; exact ⟨n,⟨x,h⟩,e⟩

lemma task_nat (n : ℕ) : (Format.nat n).task = getE n := by
  refine task_ext fun r => ?_
  change (∃ m, m = n ∧ r = Part.some m) ↔ r = Part.some n
  simp

@[effect] lemma can_task_nat : Can (INPUT n, (Format.nat n).task) := by
  simp only [task_nat]; eff

@[effect] lemma can_pair :
    Can (ALL p q : Format, p.task ⟶ₑ q.task ⟶ₑ (p ∧ₙ q).task) := by
  eff_intro p q h g
  eff_obtain x hx := h
  eff_obtain y hy := g
  eff_use Nat.pair x y
  · eff
  · change p.accepts _ ∧ q.accepts _
    rw [Nat.unpair_pair]
    exact ⟨hx,hy⟩

lemma can_unpair :
    Can (ALL p q : Format, (p ∧ₙ q).task ⟶ₑ p.task ∧ₑ q.task) := by
  eff_intro p q h
  eff_obtain z hz := h
  eff_split
  · eff_use z.unpair.1
    · eff
    · exact hz.1
  · eff_use z.unpair.2
    · eff
    · exact hz.2

lemma can_conditional :
    Can (ALL (p : Prop) (f : Format),
      (getE p ∧ₑ (ALL _ : p, f.task)) ⟶ₑ (conditional p f).task) := by
  eff_intro p f h
  eff_cases hp : p
  · eff
  · rw [conditional, ite_eq_left hp]
    eff_apply can_pair
    · eff
    eff_apply h eff_snd hp
  · rw [conditional, ite_eq_right hp]
    eff

/-! ### Correspondence calculus

`codec p A` is the task of decoding and encoding, between external format p and
internal algorithmic task A. Combinators building codecs usable via `eff`.
To apply, one can go via decoding or encoding and specify the other
task or format (`eff_apply decode p`; `eff_apply encode A`). -/

def codecPair (p : Format) (A : ETask) : ETask :=
  (p.task ⟶ₑ A) ∧ₑ (A ⟶ₑ p.task)

/-- Atomic wrapper. -/
def codec (p : Format) (A : ETask) : ETask := ⟨(codecPair p A).criterion⟩

lemma decode : Can (ALL p A, codec p A ⟶ₑ p.task ⟶ₑ A) := by
  eff_intro p A h _
  eff_change codecPair p A at h
  eff_apply h eff_fst
  eff

lemma encode : Can (ALL A p, codec p A ⟶ₑ A ⟶ₑ p.task) := by
  eff_intro A p h _
  eff_change codecPair p A at h
  eff_apply h eff_snd
  eff

lemma codec_intro :
    Can (ALL p A, (p.task ⟶ₑ A) ⟶ₑ (A ⟶ₑ p.task) ⟶ₑ codec p A) := by
  eff_intro p A _ _
  eff_change codecPair p A
  eff

lemma admits_iff_of_codec {p : Format} {A : ETask} (h : Can (codec p A)) :
    p.Admits ↔ Can A := by
  rw [admits_iff]
  constructor
  · intro; eff_apply decode p <;> eff
  · intro; eff_apply encode A <;> eff

lemma codec_trans :
    Can (ALL A B p, codec p A ⟶ₑ (A ⟶ₑ B) ⟶ₑ (B ⟶ₑ A) ⟶ₑ codec p B) := by
  eff_intro A B p h k l
  eff_apply codec_intro
  · eff_intro _
    eff_apply k
    eff_apply decode p <;> eff
  · eff_intro _
    eff_apply encode A
    · eff
    eff_apply l
    eff

@[effect] lemma codec_nat : Can (ALL n, codec (.nat n) (getE n)) := by
  eff_intro n
  eff_apply codec_intro <;> rw [task_nat] <;> eff

@[effect] lemma codec_idle : Can (codec (.nat 0) idleE) := by
  eff_apply codec_intro <;> eff

@[effect] lemma codec_require :
    Can (ALL p f A, (ALL _ : p, codec f A) ⟶ₑ codec (require p f) (ensureE p A)) := by
  eff_intro p f A h
  eff_apply codec_intro
  · rw [task_require]
    eff_intro k
    eff_obtain hp := k
    eff_split
    · eff_apply decode f
      · eff_apply h hp
      eff
    · exact hp
  · rw [task_require]
    eff_intro k
    eff_obtain hp := k
    eff_split
    · eff_apply encode A
      · eff_apply h hp
      eff
    · exact hp

@[effect] lemma codec_provide :
    Can (ALL (α : Sort*) (f : α → Format) (A : α → ETask),
      (ALL x, codec (f x) (A x)) ⟶ₑ codec (provide f) (SOME x, A x)) := by
  eff_intro α f A h
  eff_apply codec_intro
  · rw [task_provide]
    eff_intro k
    eff_obtain x := k
    eff_use x
    eff_apply decode (f x) <;> eff
  · rw [task_provide]
    eff_intro k
    eff_obtain x := k
    eff_use x
    eff_apply encode (A x) <;> eff

@[effect] lemma codec_find :
    Can (ALL (α : Sort*) [ERep α] (p : α → Prop) (f : α → Format),
      (ALL (x : α) (_ : p x), codec (f x) (getE x)) ⟶ₑ
        codec (provide fun x => require (p x) (f x)) (FIND x, p x)) := by
  unfold eFind
  eff

example :
    Can (ALL p : ℕ → Prop, codec
      (provide fun n => require (p n) (.nat n))
      (FIND n, p n)) := by eff

/-- Second codec may depend on the first payload (internal form). -/
lemma codec_pair_dependent :
    Can (ALL p q A B, codec p A ⟶ₑ (A ⟶ₑ codec q B) ⟶ₑ codec (p ∧ₙ q) (A ∧ₑ B)) := by
  eff_intro p q A B _ _
  eff_apply codec_intro
  · eff_intro _
    eff_have := can_unpair p q
    · eff
    eff_have := decode p A
    · eff
    · eff
    eff_split
    · eff
    · eff_apply decode q <;> eff
  · eff_intro _
    eff_apply can_pair
    · eff_apply encode A <;> eff
    · eff_apply encode B <;> eff

@[effect] lemma codec_pair :
    Can (ALL p q A B, codec p A ⟶ₑ codec q B ⟶ₑ codec (p ∧ₙ q) (A ∧ₑ B)) := by
  eff_intro p q A B _ _
  eff_apply codec_pair_dependent <;> eff

@[effect] lemma codec_pairs :
    Can (ALL (α β : Type*) [ERep α] [ERep β] (p : α → Format) (q : β → Format)
      (x : α × β),
      codec (p x.1) (getE x.1) ⟶ₑ codec (q x.2) (getE x.2) ⟶ₑ
        codec (.pairs p q x) (getE x)) := by
  eff_intro _ _ _ _ p q x _ _
  eff_apply codec_pair <;> eff

lemma codec_standard (α : Type*) [Primcodable α] [ERep α] [StandardCode α] :
    Can (ALL x : α, codec (.standard x) (getE x)) := by
  eff_intro x
  eff_apply codec_intro
  · unfold Format.standard
    rw [task_nat]
    eff_apply StandardCode.can_at_encode
  · unfold Format.standard
    rw [task_nat]
    eff [StandardCode.eff_encode]

@[effect] lemma codec_int : Can (ALL x, codec (.int x) (getE x)) :=
  codec_standard ℤ

@[effect] lemma codec_bool : Can (ALL x, codec (.bool x) (getE x)) := by
  rw [show Format.bool = @Format.standard Bool _ from by funext b; cases b <;> rfl]
  exact codec_standard Bool

@[effect] lemma codec_alg_code :
    Can (ALL x : ComplexCode, codec (.standard x) (getE x)) :=
  codec_standard _

@[effect] lemma codec_rat_code :
    Can (ALL x : RatCode, codec (.standard x) (getE x)) :=
  codec_standard _

/-! ### Table -/

instance {ι : Type*} [ERep ι] : ERep (Label ι) :=
  ⟨fun l => getE l.n ∧ₑ getE l.equiv⟩

@[effect] lemma can_label_fin : Eff Label.fin := by
  eff_intro n
  eff_change getE n ∧ₑ getE (Equiv.refl (Fin n))
  eff

@[effect] lemma can_label_data :
    Can (ALL (ι : Type*) [ERep ι], INPUT l : Label ι,
      getE l.n ∧ₑ getE l.equiv) := by
  eff_intro _ _ (_, h)
  eff_apply h

lemma can_label_finData :
    Can (ALL (ι : Type*) [ERep ι], INPUT _ : Label ι, finData ι) := by
  eff_intro _ _ l
  eff_apply can_finData_transfer _ _ l.equiv.symm
  all_goals eff

lemma can_make_label :
    Can (ALL (ι : Type*) [ERep ι], finData ι ⟶ₑ SOME l : Label ι, getE l) := by
  eff_intro ι _ _
  eff_obtain n e := can_equiv_fin ι
  · eff
  eff_use ⟨_,e.symm⟩
  eff_change getE n ∧ₑ getE e.symm
  eff

@[effect] lemma codec_index :
    Can (ALL (ι : Type*) [ERep ι], INPUT l : Label ι, ALL i, codec (l.index i) (getE i)) := by
  unfold Label.index
  eff_intro ι _ l i
  eff_apply codec_trans (getE (l.equiv i).val)
  · eff
  · eff_intro h
    eff_have : getE (l.equiv i)
    · eff_apply h
    eff_via l.equiv.symm (l.equiv i)
    · eff
    · simp
  · eff

lemma can_table_size :
    Can (ALL (ι : Type*) (l : Label ι) (f : ι → Format),
      (table l f).task ⟶ₑ getE l.n) := by
  eff_intro _ l f h
  eff_obtain a ha (ha') := h
  obtain ⟨v,_,he⟩ := ha
  eff_have := StandardCode.can_at_encode (List.ofFn (v ∘ l.equiv.symm))
  · rw [← he]
    eff
  eff_via (List.ofFn (v ∘ l.equiv.symm)).length
  · eff
  · simp

@[effect] lemma codec_table :
    Can (ALL (ι : Type*) [ERep ι], INPUT l : Label ι,
      ALL (f : ι → Format) (A : ι → ETask),
        (INPUT i, codec (f i) (A i)) ⟶ₑ codec (table l f) (INPUT i, A i)) := by
  eff_intro ι _ l f A c
  eff_apply codec_intro
  · eff_intro h i
    eff_apply decode (f i)
    · eff
    eff_obtain a ha := h
    obtain ⟨v,hv,he⟩ := ha
    eff_have := StandardCode.can_at_encode (List.ofFn (v ∘ l.equiv.symm))
    · rw [← he]
      eff
    eff_use v i
    · eff_via (List.ofFn (v ∘ l.equiv.symm))[(l.equiv i).val]'(by simp)
      · eff
      · simp
    · exact hv i
  · eff_intro h
    eff_have := can_label_finData ι l
    · eff
    eff_obtain v hv := can_choose_find ι _ (fun i => (f i).accepts)
    · eff
    · eff_intro i
      eff_apply encode (A i) (f i) <;> eff
    eff_use Encodable.encode (List.ofFn (v ∘ l.equiv.symm))
    · eff [StandardCode.eff_encode]
    · exact ⟨v,hv,rfl⟩

@[effect] lemma codec_function :
    Can (ALL (ι : Type*) [ERep ι] (α : ι → Type*) [∀ i, ERep (α i)]
      (f : ι → Format) (g : ∀ i, α i),
      INPUT l : Label ι,
        (INPUT i, codec (f i) (getE (g i))) ⟶ₑ codec (table l f) (getE g)) := by
  eff_intro ι _ α _ f g l _
  eff_apply codec_table ι l f (fun i => getE (g i)) <;> eff

@[effect] lemma codec_vec :
    Can (ALL (ι α : Type*) [ERep ι] [ERep α]
      (p : α → Format) (v : ι → α),
      INPUT l : Label ι, (ALL x, codec (p x) (getE x)) ⟶ₑ codec (.vec l p v) (getE v)) := by
  unfold Format.vec
  eff

@[effect] lemma codec_matrix :
    Can (ALL (ι σ α : Type*) [ERep ι] [ERep σ] [ERep α]
      (p : α → Format) (v : Matrix ι σ α),
      INPUT (l : Label ι) (m : Label σ),
        (ALL x, codec (p x) (getE x)) ⟶ₑ codec (.matrix l m p v) (getE v)) := by
  eff_intro ι σ α _ _ _ p v l m _
  eff_apply codec_vec ι (σ → α) _ _
  all_goals eff

@[effect] lemma codec_table_fin :
    Can (ALL (n : ℕ) (f : Fin n → Format) (A : Fin n → ETask),
      (INPUT i, codec (f i) (A i)) ⟶ₑ
        codec (table (.fin n) f) (getE n ∧ₑ (INPUT i, A i))) := by
  eff_intro n f A _
  eff_apply codec_intro
  · eff_intro _
    eff_have : getE n
    · eff_apply can_table_size (Fin n) (.fin n) f
      eff
    eff_split
    · eff
    · eff_apply decode (table (.fin n) f)
      · eff
      · eff
  · eff_intro _
    eff_apply encode (INPUT i, A i) <;> eff

@[effect] lemma codec_list :
    Can (ALL (α : Type*) [ERep α] (p : α → Format) (xs : List α),
      (ALL x, codec (p x) (getE x)) ⟶ₑ codec (.list p xs) (getE xs)) := by
  eff_intro α _ p xs _
  eff_apply codec_table_fin xs.length _ (fun i => getE (xs.get i))
  eff

end OAI.NumberTheory.Transcendence.Effective.Codec
