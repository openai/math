module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Option

import Mathlib.Order.WellFounded

/-!
# Hasse signatures hs:signature, recording all dimensions of reachable states by
word from root. Ordered by *first differing depth* then pointwise
comparison of *prefix sums*. Helper order reversed relative to
the L-chain: j=0 here corresponds to manuscript j=b−1.
Thus manuscript linear order is a linear extension.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hasse

/-- Word of helpers, **latest first**. -/
abbrev Word (b : ℕ) := List (Fin (2*b))

/-- Signature as the dimension of every state. -/
@[ext] structure Sig (b n : ℕ) where
  dim : Word b → ℕ
  nil : dim [] = n
  zero : ∃ w, dim w = 0
  bound : ∀ w, dim w ≤ n
  mono {w v} : dim w ≤ dim v → ∀ j, dim (j::w) ≤ dim (j::v)

namespace Sig
variable {b n : ℕ} (s t u : Sig b n)

/-- State, represented by its dimension. -/
abbrev State : Type := Set.range s.dim

/-- Dimension. -/
abbrev rank (x : s.State) : ℕ := x.1

/-- Run from ⊤. -/
def run (w : Word b) : s.State := ⟨s.dim w, w, rfl⟩

lemma rank_le (x : s.State) : s.rank x ≤ n := by
  rcases x with ⟨x,w,rfl⟩
  exact s.bound _

lemma rank_injective : Function.Injective s.rank := Subtype.val_injective

instance : OrderTop s.State where
  top := s.run []
  le_top x := (s.rank_le x).trans_eq s.nil.symm
instance : OrderBot s.State where
  bot := ⟨0,s.zero⟩
  bot_le _ := Nat.zero_le _

@[simp] lemma rank_top : s.rank ⊤ = n := s.nil
@[simp] lemma rank_bot : s.rank ⊥ = 0 := rfl

def emb (x : s.State) : Fin (n+1) := ⟨_,Nat.lt_succ_of_le (s.rank_le x)⟩
lemma emb_inj : Function.Injective s.emb :=
  fun _ _ h => s.rank_injective (congrArg Fin.val h)
instance : Fintype s.State := Fintype.ofInjective _ s.emb_inj

lemma card : Fintype.card s.State ≤ n+1 := by simpa using Fintype.card_le_of_injective _ s.emb_inj

lemma run_surjective : Function.Surjective s.run := by rintro ⟨x,w,rfl⟩; exact ⟨w,rfl⟩

/-- Transition. -/
def go (x : s.State) (j : Fin (2*b)) : s.State :=
  s.run (j::(s.run_surjective x).choose)

@[simp] lemma run_nil : s.run [] = ⊤ := rfl

@[simp] lemma run_cons (j : Fin (2*b)) (w) : s.run (j::w) = s.go (s.run w) j :=
  have h := congrArg s.rank (s.run_surjective (s.run w)).choose_spec
  s.rank_injective ((s.mono h.ge j).antisymm (s.mono h.le j))

lemma go_mono {x y : s.State} (h : x ≤ y) (j) : s.go x j ≤ s.go y j := by
  obtain ⟨_,rfl⟩ := s.run_surjective x
  obtain ⟨_,rfl⟩ := s.run_surjective y
  rw [← run_cons, ← run_cons]
  exact s.mono h j

lemma run_append_congr (v) {w w'} (h : s.run w = s.run w') :
    s.run (v ++ w) = s.run (v ++ w') := by
  induction v with
  | nil => exact h
  | cons _ _ ih => simp only [List.cons_append, run_cons, ih]

lemma reach (x : s.State) : ∃ w, w.length ≤ n ∧ s.run w = x := by
  obtain ⟨w, hw, hw'⟩ := WellFounded.has_min (measure (fun w : Word b => w.length)).wf
    {w | s.run w = x} (s.run_surjective x)
  refine ⟨w, ?_, hw⟩
  suffices w.length + 1 ≤ Fintype.card s.State from
    Nat.le_of_succ_le_succ (this.trans s.card)
  let f (i : Fin (w.length + 1)) := s.run (w.drop i)
  suffices Function.Injective f by simpa using Fintype.card_le_of_injective f this
  have h {i j} (h : f i = f j) : ¬ i < j := by
    intro hij
    apply hw' (w.take i ++ w.drop j)
    · rw [Set.mem_ofPred, ← s.run_append_congr _ h, List.take_append_drop]
      exact hw
    · change List.length _ < w.length
      rw [List.length_append,List.length_take,List.length_drop]
      omega
  exact fun _ _ e => (not_lt.mp (h e.symm)).antisymm (not_lt.mp (h e))

/-- Agreement through depth d. -/
def Agree (d : ℕ) : Prop := ∀ w : Word b, w.length ≤ d → s.dim w = t.dim w

lemma agree_zero : s.Agree t 0 := by simp [Agree,s.nil,t.nil]

lemma eq_of_agree (h : s.Agree t (n+1)) : s = t := by
  apply Sig.ext
  funext w
  induction w with
  | nil => rw [s.nil,t.nil]
  | cons j w ih =>
    obtain ⟨v,hv,h'⟩ := s.reach (s.run w)
    have h'' : s.dim v = s.dim w := congrArg s.rank h'
    have ht : t.run v = t.run w :=
      t.rank_injective ((h v (by omega)).symm.trans (h''.trans ih))
    rw [show s.dim (j::w) = s.dim (j::v) from
      congrArg s.rank (s.run_append_congr [j] h'.symm), h _ (by simpa)]
    exact congrArg t.rank (t.run_append_congr [j] ht)

instance : Finite (Sig b n) := by
  let W (d : ℕ) := {w : Word b // w.length ≤ d}
  have (d : ℕ) : Finite (W d) := by
    induction d with
    | zero =>
      refine Finite.of_injective (fun _ => Unit.unit) ?_
      rintro ⟨w,hw⟩ ⟨v,hv⟩ _
      simp at hw hv
      subst w; subst v; rfl
    | succ d ih =>
      let f : Option (Fin (2*b) × W d) → W (d+1)
        | none => ⟨[],by simp⟩
        | some (j,w) => ⟨j::w.val, by simpa using w.property⟩
      refine Finite.of_surjective f ?_
      rintro ⟨_|⟨j,w⟩,hw⟩
      · exact ⟨none,rfl⟩
      · exact ⟨some (j,⟨w,by simpa using hw⟩), rfl⟩
  refine Finite.of_injective (fun s (w : W (n+1)) => s.emb (s.run w.val)) ?_
  exact fun _ _ h => eq_of_agree _ _ fun w hw =>
    congrArg Fin.val (congrFun h ⟨w,hw⟩)

/-- Through helper i (exclusive). -/
def score (w : Word b) (i : Fin (2*b+1)) : ℕ :=
  ∑ j : Fin (2*b) with j.val < i.val, s.dim (j::w)

@[simp] lemma score_zero (w) : s.score w 0 = 0 := by simp [score]

lemma score_succ (w) (j : Fin (2*b)) :
    s.score w j.succ = s.score w j.castSucc + s.dim (j::w) := by
  unfold score
  have h : Finset.univ.filter (fun k : Fin (2*b) => k.val < j.succ.val) =
      insert j (Finset.univ.filter (fun k => k.val < j.castSucc.val)) := by
    ext k
    simp; omega
  rw [h, Finset.sum_insert (by simp), add_comm]

lemma score_eq (w) : (∀ i, s.score w i = t.score w i) ↔
    ∀ j, s.dim (j::w) = t.dim (j::w) := by
  constructor
  · intro h j
    simpa [score_succ,h j.castSucc] using h j.succ
  · intro h i; simp [score,h]


instance : LE (Sig b n) := ⟨fun s t =>
  ∀ w : Word b, s.Agree t w.length → ∀ i, s.score w i ≤ t.score w i⟩

lemma le_iff : s ≤ t ↔
    ∀ w : Word b, s.Agree t w.length → ∀ i, s.score w i ≤ t.score w i := Iff.rfl

variable {s t u}

lemma Agree.weaken {d e} (h : s.Agree t d) (he : e ≤ d) :
    s.Agree t e := fun _ hw => h _ (hw.trans he)

lemma Agree.symm {d} (h : s.Agree t d) : t.Agree s d := fun _ hw => (h _ hw).symm

lemma agree_succ {d} : s.Agree t (d+1) ↔
    ∀ w : Word b, w.length ≤ d → ∀ i, s.score w i = t.score w i := by
  simp only [score_eq]
  constructor
  · exact fun h w hw j => h _ (by simpa)
  · rintro h (_|⟨j,w⟩) hw
    · rw [s.nil,t.nil]
    · exact h w (by simpa using hw) j

lemma agree_of_sandwich (hst : s ≤ t) (htu : t ≤ u) {d} (h : s.Agree u d) :
    s.Agree t d ∧ t.Agree u d := by
  induction d with
  | zero => exact ⟨agree_zero _ _,agree_zero _ _⟩
  | succ d ih =>
    obtain ⟨h₁,h₂⟩ := ih (h.weaken (Nat.le_succ d))
    rw [agree_succ,agree_succ]
    rw [agree_succ] at h
    constructor <;> intro w hw i
    all_goals
      have := hst w (h₁.weaken hw) i
      have := htu w (h₂.weaken hw) i
      have := h w hw i
      omega

instance : PartialOrder (Sig b n) where
  le_refl _ _ _ _ := le_rfl
  le_trans _ _ _ h h' w e i :=
    let ⟨e₁,e₂⟩ := agree_of_sandwich h h' e
    (h w e₁ i).trans (h' w e₂ i)
  le_antisymm _ _ h h' := eq_of_agree _ _
    (agree_of_sandwich h h' (fun _ _ => rfl)).1

end Sig
end OAI.NumberTheory.Langlands.LatticeModifications.Hasse
