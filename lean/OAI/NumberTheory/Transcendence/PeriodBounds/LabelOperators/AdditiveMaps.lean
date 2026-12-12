module

public import OAI.NumberTheory.Transcendence.PeriodBounds.LabelOperators.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.LabelOperators

open LimitStates Filter Function

variable {ι : Type} [Digit] {S : Scale ι} (T : LabelOperators S)
variable {X Y Z W : ι → Type}
  [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]
  [∀ i, Alphabet (Y i)] [∀ i, AddCommGroup (Y i)] [S.Narrow Y]
  [∀ i, Alphabet (Z i)] [∀ i, AddCommGroup (Z i)] [S.Narrow Z]
  [∀ i, Alphabet (W i)] [∀ i, AddCommGroup (W i)] [S.Narrow W]
variable {a a' : T.Obj X} {b b' : T.Obj Y} {c : T.Obj Z}
variable {f g : ∀ i, X i →+ Y i}

namespace Map

variable {T}

theorem id (a : T.Obj X) : T.Map (fun _ => .id _) a a := T.arrow_id_iff.mpr le_rfl

theorem comp {g : ∀ i, Y i →+ Z i} (hg : T.Map g b c) (hf : T.Map f a b) :
    T.Map (fun i => (g i).comp (f i)) a c :=
  T.arrow_comp hg hf

theorem congr' (hf : T.Map f a b) (e : ∀ᶠ i in S.U, f i = g i) : T.Map g a b :=
  T.arrow_congr hf e

theorem congr (hf : T.Map f a b) (e : ∀ i, f i = g i) : T.Map g a b :=
  funext e ▸ hf

theorem add (hf : T.Map f a b) (hg : T.Map g a b) : T.Map (f + g) a b :=
  T.arrow_add hf hg

theorem neg (hf : T.Map f a b) : T.Map (-f) a b :=
  T.arrow_neg hf

theorem sub (hf : T.Map f a b) (hg : T.Map g a b) : T.Map (f - g) a b := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem mono_left (hf : T.Map f a b) (ha : a ≤ a') : T.Map f a' b :=
  hf.comp (T.arrow_id_iff.mpr ha)

theorem anti_right (hf : T.Map f a b) (hb : b' ≤ b) : T.Map f a b' :=
  (T.arrow_id_iff.mpr hb).comp hf

theorem sum {J : Type*} {s : Finset J} {F : J → ∀ i, X i →+ Y i}
    (h : ∀ j ∈ s, T.Map (F j) a b) : T.Map (∑ j ∈ s, F j) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact T.arrow_zero ..
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih fun j' hj' => h j' (Finset.mem_insert_of_mem hj'))

theorem prod {g : ∀ i, X i →+ Z i} (hf : T.Map f a b) (hg : T.Map g a c) :
    T.Map (fun i => (f i).prod (g i)) a (T.pack b c) :=
  (((T.arrow_inl ..).comp hf).add ((T.arrow_inr ..).comp hg)).congr fun i => by
    ext <;> simp

theorem coprod {g : ∀ i, Z i →+ Y i} (hf : T.Map f a b) (hg : T.Map g c b) :
    T.Map (fun i => (f i).coprod (g i)) (T.pack a c) b :=
  (hf.comp (T.arrow_fst ..)).add (hg.comp (T.arrow_snd ..))

theorem prodMap {g : ∀ i, Z i →+ W i} {d : T.Obj W}
    (hf : T.Map f a b) (hg : T.Map g c d) :
    T.Map (fun i => (f i).prodMap (g i)) (T.pack a c) (T.pack b d) :=
  (hf.comp (T.arrow_fst ..)).prod (hg.comp (T.arrow_snd ..))

end Map

theorem arrow_neg_iff : T.Map (-f) a b ↔ T.Map f a b :=
  ⟨fun h => by simpa using h.neg, Map.neg⟩

theorem arrow_to_pack {f : ∀ i, X i →+ Y i × Z i} :
    T.Map f a (T.pack b c) ↔
      T.Map (fun i => (AddMonoidHom.fst _ _).comp (f i)) a b ∧
      T.Map (fun i => (AddMonoidHom.snd _ _).comp (f i)) a c :=
  ⟨fun h => ⟨(T.arrow_fst ..).comp h, (T.arrow_snd ..).comp h⟩,
   fun h => h.1.prod h.2⟩

theorem arrow_from_pack {f : ∀ i, X i × Y i →+ Z i} :
    T.Map f (T.pack a b) c ↔
      T.Map (fun i => (f i).comp (.inl _ _)) a c ∧ T.Map (fun i => (f i).comp (.inr _ _)) b c := by
  refine ⟨fun h => ⟨h.comp (T.arrow_inl ..), h.comp (T.arrow_inr ..)⟩,
    fun h => (h.1.coprod h.2).congr fun i => ?_⟩
  apply AddMonoidHom.ext
  rintro ⟨x,y⟩
  change f i (x,0) + f i (0,y) = _
  rw [← map_add]; simp

theorem pack_le {c : T.Obj (fun i => X i × Y i)} :
    T.pack a b ≤ c ↔ T.Map (fun _ => .fst _ _) c a ∧ T.Map (fun _ => .snd _ _) c b :=
  T.arrow_id_iff.symm.trans (T.arrow_to_pack)

theorem le_pack {c : T.Obj (fun i => X i × Y i)} :
    c ≤ T.pack a b ↔ T.Map (fun _ => .inl _ _) a c ∧ T.Map (fun _ => .inr _ _) b c :=
  T.arrow_id_iff.symm.trans (T.arrow_from_pack)

theorem arrow_prod_iff {g : ∀ i, X i →+ Z i} :
    T.Map (fun i => (f i).prod (g i)) a (T.pack b c) ↔ T.Map f a b ∧ T.Map g a c :=
  T.arrow_to_pack

theorem arrow_coprod_iff {g : ∀ i, Z i →+ Y i} :
    T.Map (fun i => (f i).coprod (g i)) (T.pack a c) b ↔ T.Map f a b ∧ T.Map g c b := by
  rw [T.arrow_from_pack]
  simp

end OAI.NumberTheory.Transcendence.PeriodBounds.LabelOperators
