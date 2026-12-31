module

public import OAI.NumberTheory.Langlands.Tensor.Sheet.ForkOps
public import OAI.NumberTheory.Langlands.Tensor.Format.Map

/-! # Explicit binary tag format -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor

variable {X α β γ A B C : Type} {s : Finset X}

namespace SFormat

/-- Dependent Bool pairing. -/
abbrev duo {P : Bool → Sort*} (a : P false) (b : P true) : ∀ i, P i
  | false => a
  | true => b

abbrev duoIdx (α β : Type) : Bool → Type := duo α β

def duoEquiv (α β : Type) : α ⊕ β ≃ (Σ i, duoIdx α β i) where
  toFun := Sum.elim (fun i => ⟨false,i⟩) (fun j => ⟨true,j⟩)
  invFun p := duo (P := fun i => duoIdx α β i → _) Sum.inl Sum.inr p.1 p.2
  left_inv := by rintro (_|_) <;> rfl
  right_inv := by rintro ⟨_|_,_⟩ <;> rfl

def sum (s : Finset X) (hs : s.Nonempty) (a : SFormat X α) (b : SFormat X β)
    (ha : a.fmt.On s) (hb : b.fmt.On s) : SFormat X (α ⊕ β) :=
  (direct (α := duoIdx α β) s hs (duo a b) (duo ha hb)).pull (duoEquiv α β).toEmbedding

variable (hs : s.Nonempty) {a : SFormat X α} {b : SFormat X β}
    (ha : a.fmt.On s) (hb : b.fmt.On s)

abbrev duoFam (a : SFormat X α) (b : SFormat X β) (i) : Format X (duoIdx α β i) :=
  (duo (P := fun i => SFormat X (duoIdx α β i)) a b i).fmt

theorem on_sum : (sum s hs a b ha hb).fmt.On s :=
  fun _ h _ _ => Format.on_direct s hs (duoFam a b) (duo ha hb) h _ _

@[simp] theorem sum_left (x i j) :
    (sum s hs a b ha hb).fmt.eqAt x (.inl i) (.inl j) ↔ a.fmt.eqAt x i j :=
  Format.direct_eqAt_same s hs (duoFam a b) (duo ha hb) _ false _ _

@[simp] theorem sum_right (x i j) :
    (sum s hs a b ha hb).fmt.eqAt x (.inr i) (.inr j) ↔ b.fmt.eqAt x i j :=
  Format.direct_eqAt_same s hs (duoFam a b) (duo ha hb) _ true _ _

@[simp] theorem sum_lr (x i j) :
    (sum s hs a b ha hb).fmt.eqAt x (.inl i) (.inr j) ↔ x ∉ s :=
  ⟨fun h hx => Bool.false_ne_true (Format.direct_eqAt_tag s hs (duoFam a b) (duo ha hb) _ _ _ hx h),
    fun hx => on_sum hs ha hb hx _ _⟩

@[simp] theorem sum_rl (x i j) :
    (sum s hs a b ha hb).fmt.eqAt x (.inr i) (.inl j) ↔ x ∉ s :=
  ⟨fun h => (sum_lr hs ha hb ..).mp (Format.eqAt_symm h),
    fun hx => on_sum hs ha hb hx _ _⟩

@[simp] theorem sum_score : (sum s hs a b ha hb).score = Sum.elim a.score b.score :=
  funext (by rintro (_|_) <;> rfl)

end SFormat

namespace Sheet

theorem mk_on [Countable α] {a : SFormat X α} {v : α → A}
    (h : (mk a v).support ⊆ s) : a.fmt.On s :=
  Format.on_iff.mpr (by rwa [support_mk] at h)

theorem mk_on' [Countable α] {a : SFormat X α} {v : α → A}
    (h : a.fmt.On s) : (mk a v).support ⊆ s := by
  rw [support_mk]; exact Format.on_iff.mp h

open SFormat in
theorem fork_mk [Countable α] [Countable β]
    (hs : s.Nonempty)
    {a : SFormat X α} {b : SFormat X β} {v : α → A} {w : β → A}
    (hx : (mk a v).support ⊆ s) (hy : (mk b w).support ⊆ s) :
    fork s (mk a v) (mk b w) =
      mk (.sum s hs a b (mk_on hx) (mk_on hy)) (Sum.elim v w) := by
  let : ∀ i, Countable (duoIdx α β i) := duo ‹Countable α› ‹Countable β›
  rw [fork_def hs hx hy]
  trans direct s hs (fun i => mk (α := duoIdx α β i)
    (duo (P := fun i => SFormat X (duoIdx α β i)) a b i)
    (duo (P := fun i => duoIdx α β i → A) v w i)) (duo hx hy)
  · exact direct_congr _ (by rintro (_|_) <;> rfl)
  rw [direct_mk]
  exact (reindex (duoEquiv α β) (fun _ _ _ => .rfl) (fun _ => rfl)
    (by rintro (_|_) <;> rfl)).symm

variable (hs : s.Nonempty) {x y : Sheet X A}
    (hx : x.support ⊆ s) (hy : y.support ⊆ s)
include hs hx hy

theorem fork_comm : fork s x y = fork s y x := by
  induction x using inductionOn
  induction y using inductionOn
  rw [fork_mk hs hx hy, fork_mk hs hy hx]
  refine reindex (.sumComm ..) ?_ ?_ ?_
  · rintro _ (_|_) (_|_) <;> simp
  · rintro (_|_) <;> rfl
  · rintro (_|_) <;> rfl

omit hs hx hy in
theorem map_fork (s : Finset X) (x y : Sheet X A) (f : A → B) :
    (fork s x y).map f = fork s (x.map f) (y.map f) := by
  by_cases h : s.Nonempty ∧ x.support ⊆ s ∧ y.support ⊆ s
  · obtain ⟨hs,hx,hy⟩ := h
    induction x using inductionOn
    induction y using inductionOn
    rw [fork_mk hs hx hy, map_mk, map_mk, map_mk,
      fork_mk hs (mk_on' (mk_on hx)) (mk_on' (mk_on hy))]
    congr 1
    exact funext (by rintro (_|_) <;> rfl)
  · simp [fork,h]

theorem fork_zipWith {z : Sheet X B} (hz : z.support ⊆ s) (f : A → B → C) :
    (fork s x y).zipWith z f = fork s (x.zipWith z f) (y.zipWith z f) := by
  induction x using inductionOn with | mk a v =>
  induction y using inductionOn with | mk b w =>
  induction z using inductionOn with | mk c u =>
  rw [fork_mk hs hx hy, zipWith_mk, zipWith_mk, zipWith_mk]
  have hc := mk_on hz
  rw [fork_mk hs (mk_on' (a := a.prod c) ((mk_on hx).prod hc)) (mk_on' (a := b.prod c) ((mk_on hy).prod hc))]
  refine reindex (.sumProdDistrib ..) ?_ ?_ ?_
  · rintro t ⟨_|_,_⟩ ⟨_|_,_⟩ <;> simp
    all_goals exact fun h => hc h _ _
  · rintro ⟨_|_,_⟩ <;> rfl
  · rintro ⟨_|_,_⟩ <;> rfl

omit hx hy in
theorem pack_fork {ι : Type} [Countable ι]
    {x y : Sheet X (ι → A)} (hx : x.support ⊆ s) (hy : y.support ⊆ s)
    {a : Format X ι} (ha : a.On s) :
    (fork s x y).pack a = fork s (x.pack a) (y.pack a) :=
  fork_zipWith hs hx hy (mk_on' (a := .zero a) (v := id) ha) (fun v i => v i)

end Sheet
end OAI.NumberTheory.Langlands.Tensor
