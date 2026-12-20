module

public import OAI.NumberTheory.RankCircuits.Aero.Ledger

/-! # Reading assets -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

variable {S K α β γ : Type} [Field K] {P : Market S K}
variable {X Y : Type}

/-- Basis vectors on a layout. -/
def labels (P : Market S K) (L : Layout S X) (f : α → X) : Ledger P α :=
  post P L (fun x a => if f a = x then 1 else 0)

@[simp] lemma pre_labels (h : β → α) (L : Layout S X) (f) :
    pre h (labels P L f) = labels P L (f ∘ h) :=
  pre_post ..

lemma labels_add (L : Layout S X) (f : α → X) (M : Layout S Y) (g : α → Y) :
    labels P L f + labels P M g = labels P (L.prod M) (fun a => (f a, g a)) := by
  unfold labels
  rw [post_add]
  congr 1
  ext ⟨x,y⟩ a
  by_cases h : f a = x <;> simp [h]

lemma labels_sum {I : Type} [Fintype I] {X : I → Type}
    (L : ∀ i, Layout S (X i)) (f : ∀ i, α → X i) :
    ∑ i, labels P (L i) (f i) = labels P (Layout.pi L) (fun a i => f i a) := by
  unfold labels
  rw [post_sum]
  congr 1
  ext x a
  rw [Finset.prod_apply]
  split
  · subst x
    simp
  · rename_i h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

lemma labels_zero : labels P (.subsingle S Unit) (fun _ : α => ()) = 0 := by
  simp [labels]
  exact post_zero


variable [Nonempty α]

lemma labels_le [Finite X] [Finite Y] {L : Layout S X} {M : Layout S Y}
    {f : α → X} {g : α → Y}
    (h : ∀ s a b, L.rel s (f a) (f b) → M.rel s (g a) (g b)) :
    labels P M g ≤ labels P L f := by
  let := Fintype.ofFinite X
  have : Nonempty Y := ⟨g (Classical.arbitrary _)⟩
  obtain ⟨k,hk,hfg⟩ := QPrice.local_extend (fun _ => True) f g fun _ _ _ _ _ => h _ _ _
  apply post_push k hk
  intro y
  ext a
  rw [Finset.sum_apply, Finset.sum_eq_single (f a)]
  · rw [hfg _ trivial]; simp [apply_ite (fun t : α → K => t a)]
  · intro x _ h
    split
    · exact ite_eq_right (Ne.symm h)
    · rfl
  · simp

lemma labels_eq [Finite X] [Finite Y] {L : Layout S X} {M : Layout S Y}
    {f : α → X} {g : α → Y}
    (h : ∀ s a b, L.rel s (f a) (f b) ↔ M.rel s (g a) (g b)) :
    labels P L f = labels P M g :=
  le_antisymm (labels_le fun _ _ _ => (h ..).mpr) (labels_le fun _ _ _ => (h ..).mp)

lemma stock_labels [Finite X] (L : Layout S X) (f : α → X) :
    Stock (labels P L f) where
  pos := by rw [← labels_zero]; exact labels_le (fun _ _ _ _ => trivial)
  clone := by rw [labels_add]; exact labels_le fun _ _ _ h => ⟨h,h⟩


variable [Finite α]

lemma cost_labels_nonneg [Finite X] (L : Layout S X) {f : α → X}
    (hf : Function.Injective f) : 0 ≤ cost (labels P L f) := by
  let := Fintype.ofFinite α
  rw [labels,cost_post]
  apply (embedBot_le (x:=0)).mpr
  obtain ⟨a⟩ : Nonempty α := inferInstance
  refine le_trans ?_ (P.q.entry_le_val L _ (f a))
  simp [hf.eq_iff]

lemma cost_labels_uniform [Finite X] {s : Finset S} (hs : s.Nonempty)
    {L : Layout S X} {f : α → X}
    (h : ∀ i a b, L.rel i (f a) (f b) ↔ (i ∈ s → a = b)) :
    cost (labels P L f) = ↑(P.q.width s * Real.log (Nat.card α)) := by
  let := Fintype.ofFinite α
  rw [labels,cost_post,Nat.card_eq_fintype_card]
  simpa only [show OAI.NumberTheory.ExtendedRiemannHypothesis.View.push f (fun _ => (1:K)) =
      fun x => ∑ a, if f a = x then 1 else 0 from funext fun x => OAI.NumberTheory.ExtendedRiemannHypothesis.View.push_apply ..,
    embedBot_coe] using congrArg embedBot (P.q.val_uniform hs f h)

/-- Stamp: print a label reading. -/
def stamp (P : Market S K) (s : S) (f : α → X) : Ledger P α :=
  labels P (.atom s _) (Set.rangeFactorization f)

lemma stock_stamp (s : S) (f : α → X) : Stock (stamp P s f) := stock_labels ..

lemma stamp_eq [Finite X] (s : S) (f : α → X) :
    stamp P s f = labels P (.atom s X) f := by
  exact labels_eq (by simp [Subtype.ext_iff])


lemma stamp_mono (s : S) {f : α → X} {g : α → Y}
    (h : ∀ a b, g a = g b → f a = f b) :
    stamp P s f ≤ stamp P s g :=
  labels_le fun _ a b hab e => Subtype.ext (h a b (congrArg Subtype.val (hab e)))

lemma stamp_congr (s : S) {f : α → X} {g : α → Y}
    (h : ∀ a b, f a = f b ↔ g a = g b) :
    stamp P s f = stamp P s g :=
  le_antisymm (stamp_mono _ fun _ _ => (h ..).mpr) (stamp_mono _ fun _ _ => (h ..).mp)

omit [Nonempty α] in
@[simp] lemma pre_stamp [Finite β] [Nonempty β] (h : β → α) (s : S) (f : α → X) :
    pre h (stamp P s f) = stamp P s (f ∘ h) := by
  rw [stamp,pre_labels]
  exact labels_eq (by simp [Subtype.ext_iff])

lemma stamp_sum {I : Type} [Fintype I] {X : I → Type} (s : S) (f : ∀ i, α → X i) :
    ∑ i, stamp P s (f i) = stamp P s (fun a i => f i a) := by
  unfold stamp
  rw [labels_sum]
  apply labels_eq
  intro t _ _
  by_cases h : t = s <;> simp [h,Subtype.ext_iff,funext_iff]

lemma repeatBy_stamp (I : Type) [Fintype I] (s : S) (f : α → X) :
    repeatBy I (stamp P s f) = stamp P s (fun a i => f (a i)) := by
  simp [repeatBy_apply,stamp_sum,Function.comp_def]


lemma cost_stamps {I : Type} [Fintype I] [Nonempty I] (f : I → S) :
    cost (∑ i, stamp P (f i) (@id α)) =
      ↑(P.q.width (Finset.univ.image f) * Real.log (Nat.card α)) := by
  simp_rw [stamp_eq]
  rw [labels_sum]
  exact cost_labels_uniform (Finset.univ_nonempty.image _) (by simp [eq_comm])

lemma cost_stamp (s : S) :
    cost (stamp P s (@id α)) = ↑(P.q.width {s} * Real.log (Nat.card α)) := by
  simpa using cost_stamps (α:=α) (P:=P) (fun _ : Unit => s)

lemma stamp_copy (s t : S) (f : α → X) :
    stamp P s f + stamp P t f ≤
      stamp P s f + coin (P.q.dist s t * Real.log (Nat.card (Set.range f))) := by
  rw [← post_eq_coin _ (P.q.val_wire s t (Set.range f)), stamp, stamp, labels_add,
    labels,labels, post_add]
  refine post_pull (fun p => (p.1,p.1,p.2))
    (fun _ _ _ h => ⟨h.1,h⟩)
    (fun _ _ h => congrArg Prod.snd h) ?_
  rintro ⟨x,y⟩
  ext a
  by_cases e : Set.rangeFactorization f a = x
  · by_cases h : x = y <;> simp [wire,e,h]
  · simp [e]

lemma stamp_move (s t : S) (f : α → X) :
    stamp P t f ≤ stamp P s f + coin (P.q.dist s t * Real.log (Nat.card (Set.range f))) :=
  (le_add_of_nonneg_left (stock_stamp ..).pos).trans (stamp_copy ..)
