module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Band
public import OAI.NumberTheory.Langlands.FRep.RootsClass
public import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic

/-! Tensor words and simple roots. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Light

open Extensions

open FRep

variable {α β : Type*} {I J : Type*} [Fintype I] [Fintype J]

def bag (f : I → α) : Multiset α := Finset.univ.val.map f

lemma bag_sum (f : I → α) : bag f = ∑ i, ({f i} : Multiset α) := by
  unfold bag
  generalize (Finset.univ (α := I)) = s
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
      rw [Finset.sum_insert h, ← ih, Finset.insert_val_of_notMem h]
      simp

lemma bag_comp (f : J → α) (e : I ≃ J) : bag (f ∘ e) = bag f := by
  rw [bag_sum, bag_sum]
  exact e.sum_comp (fun j ↦ ({f j} : Multiset α))

lemma bag_map (f : I → α) (g : α → β) : (bag f).map g = bag (g ∘ f) :=
  Multiset.map_map _ _ _

lemma mem_bag (f : I → α) (x : α) : x ∈ bag f ↔ ∃ i, f i = x := by simp [bag]

lemma bag_count_one [DecidableEq α] (f : I → α) (x : α) :
    (bag f).count x = 1 ↔ ∃! i, f i = x := by
  rw [bag, Multiset.count_map]
  change (Finset.univ.filter (fun i ↦ x = f i)).card = 1 ↔ _
  rw [Finset.card_eq_one]
  simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨i, h⟩
    exact ⟨i, ((h i).mpr rfl).symm, fun j e ↦ (h j).mp e.symm⟩
  · rintro ⟨i, e, h⟩
    exact ⟨i, fun j ↦ ⟨fun w ↦ h j w.symm, by rintro rfl; exact e.symm⟩⟩

lemma bag_fin (n : ℕ) (s : Multiset α) (h : s.card = n) :
    ∃ f : Fin n → α, bag f = s := by
  induction s using Multiset.induction_on generalizing n with
  | empty =>
      simp at h
      subst n
      exact ⟨Fin.elim0, by simp [bag]⟩
  | cons a s ih =>
      simp at h
      subst n
      obtain ⟨f, hf⟩ := ih _ rfl
      refine ⟨Fin.cons a f, ?_⟩
      rw [bag_sum, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, ← bag_sum, hf, Multiset.singleton_add]

lemma tensor_bag [Mul α] (f : I → α) (g : J → α) :
    (bag f).tensor (bag g) = bag (fun ij : I × J ↦ f ij.1 * g ij.2) := by
  classical
  rw [bag_sum f, bag_sum (fun ij : I × J ↦ _), Fintype.sum_prod_type]
  generalize (Finset.univ (α := I)) = s
  induction s using Finset.induction_on <;> simp_all [bag_map]
  exact bag_sum _

variable {k : Type} [Field k]

def words (s : Multiset k) : ℕ → Multiset k
  | 0 => {1}
  | n + 1 => s.tensor (words s n)

lemma words_bag (f : I → k) (n : ℕ) :
    words (bag f) n = bag (fun w : Fin n → I ↦ ∏ i, f (w i)) := by
  induction n with
  | zero => simp [words, bag_sum]
  | succ n ih =>
      rw [words, ih, tensor_bag]
      symm
      rw [← bag_comp _ (Fin.consEquiv (fun _ ↦ I))]
      simp [Fin.prod_univ_succ, Function.comp_def, Fin.consEquiv]

lemma roots_power {G : Type*} [Group G] [IsAlgClosed k] (x : Class k G) (n : ℕ) (g : G) :
    (x ^ n).roots g = words (x.roots g) n := by
  induction n with
  | zero => simp [words]
  | succ n ih => rw [pow_succ', Class.roots_mul, ih, words]

open Classical in
/-- Has a frequency occurring once in tensor degree `n`. -/
def Flash (s : Multiset k) (n : ℕ) : Prop := ∃ a, (words s n).count a = 1

lemma flash_iff [DecidableEq k] (s : Multiset k) (n : ℕ) :
    Flash s n ↔ ∃ a, (words s n).count a = 1 := by
  unfold Flash
  convert Iff.rfl

lemma flash_bag (f : I → k) (n : ℕ) :
    Flash (bag f) n ↔ ∃ a, ∃! w : Fin n → I, ∏ i, f (w i) = a := by
  classical
  simp_rw [Flash, words_bag, bag_count_one]

lemma Flash.map {s : Multiset k} {n : ℕ} (h : Flash s n)
    {L : Type} [Field L] (e : k ≃+* L) : Flash (s.map e) n := by
  obtain ⟨f, hf⟩ := bag_fin _ s rfl
  rw [← hf, flash_bag] at h
  rw [← hf, bag_map, flash_bag]
  obtain ⟨a, u⟩ := h
  refine ⟨e a, ?_⟩
  simpa only [Function.comp_apply, ← map_prod, EmbeddingLike.apply_eq_iff_eq] using u

lemma flash_scale_bag {n : ℕ} {f : I → k} (h : Flash (bag f) n) {z : k} (hz : z ≠ 0) :
    Flash (bag (fun i ↦ z * f i)) n := by
  obtain ⟨a, u⟩ := (flash_bag _ _).mp h
  refine (flash_bag _ _).mpr ⟨z ^ n * a, ?_⟩
  simpa [Finset.prod_mul_distrib, hz] using u

lemma peak_bag (f : I → k) {n : ℕ} (hn : 0 < n) (h : Flash (bag f) n) :
    ∃ i, ∀ w : Fin n → I, ∏ j, f (w j) = f i ^ n → ∀ j, w j = i := by
  obtain ⟨a, w, e, u⟩ := (flash_bag _ _).mp h
  let j₀ : Fin n := ⟨0, hn⟩
  have eq (j : Fin n) : w j = w j₀ := by
    have h' := u (w ∘ Equiv.swap j₀ j) ((Equiv.prod_comp (Equiv.swap j₀ j) (f ∘ w)).trans e)
    simpa using congrFun h' j₀

  let i := w j₀
  have p : f i ^ n = a := by
    change ∏ j, f (w j) = a at e
    rw [show w = fun _ ↦ i from funext eq] at e
    simpa using e
  exact ⟨i, fun v t j ↦ (congrFun (u v (t.trans p)) j).trans (eq j)⟩

lemma Flash.band {s : Multiset k} {n : ℕ} (h : Flash s n) (hn : 0 < n)
    [DecidableEq k] :
    ∃ b : Band k, b.letters = s ∧ b.Exposed n ∧ b.letters.count b.peak = 1 := by
  obtain ⟨f, hf⟩ := bag_fin _ s rfl
  obtain ⟨i, u⟩ := peak_bag f hn (hf.symm ▸ h)
  refine ⟨⟨bag f, f i, (mem_bag _ _).mpr ⟨i, rfl⟩⟩, hf, ?_, ?_⟩
  · rintro ⟨t, l, e, m, a, ha, ne⟩
    obtain ⟨g, rfl⟩ := bag_fin _ t l
    have exists_w (j : Fin n) : ∃ w, f w = g j :=
      (mem_bag _ _).mp (m _ ((mem_bag _ _).mpr ⟨j, rfl⟩))
    choose w hw using exists_w
    obtain ⟨j, rfl⟩ := (mem_bag _ _).mp ha
    apply ne
    change g j = f i
    rw [← hw, u w]
    simp_rw [hw]
    exact e
  · refine (bag_count_one f (f i)).mpr ⟨i, rfl, ?_⟩
    intro j e
    exact u (fun _ ↦ j) (by simp; rw [e]) ⟨0, hn⟩

lemma Flash.scale {s : Multiset k} {n : ℕ} (h : Flash s n) {z : k} (hz : z ≠ 0) :
    Flash (s.map (z * ·)) n := by
  obtain ⟨f, hf⟩ := bag_fin _ s rfl
  rw [← hf] at *
  rw [bag_map]
  exact flash_scale_bag h hz

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Light
