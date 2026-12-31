module

public import OAI.NumberTheory.Langlands.Search.Tile.Route
public import OAI.NumberTheory.Langlands.Search.Wald.Run.Success
import Mathlib.Logic.Equiv.Fintype

/-!
# Assignment of labels on a leaf

The book reserves candidate labels in each lane and a spare label in each stratum.
At one tuple factor we test one candidate per lane. These assign actual test labels
on each block panel, shuffling the lane positions cyclically depending on the factor.

To specify the whole footprint we also need a **paint**. Use each test label as its
virtual marker label unless it coincides with the winning label; in that case use
the spare. Equivalently swap the winning label with the spare (also giving a proposal
for the winner port in any stratum).

This file verifies the resulting rig and its causal properties. For any fixed factor
and leaf the paint is uniform when we permute copies.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile
open Wald

abbrev Factor (g n : ℕ) := Turn g n × Pos g n
abbrev Tint (g n : ℕ) := ∀ a, Θ n → Equiv.Perm (Copy g n a)
abbrev Paints (g n k : ℕ) := ∀ a, Paint g n k a
abbrev Picks (g n k : ℕ) := Ax g → Pick n k

variable {g n k : ℕ}

lemma factor_card (g n : ℕ) : Fintype.card (Factor g n) = T g n ^ 3 := by
  simp [Factor, Turn, Pos, turns, pow_succ]

namespace Paints
variable (C : Paints g n k)

def OK : Prop := ∀ a, (C a).OK

def ideal (p : Picks g n k) : Rigs g n k :=
  fun a => .ideal (C a) (p a)

def tint (π : Tint g n) : Paints g n k :=
  fun a => ⟨fun θ q => π a θ ((C a).copy θ q)⟩

lemma tint_mul (π ρ : Tint g n) :
    C.tint (π * ρ) = (C.tint ρ).tint π := rfl

variable {C} {C' : Paints g n k}

lemma OK.valid (hc : C.OK) (p) : (C.ideal p).Valid :=
  fun a => Rig.ideal_ok (hc a) (p a)

lemma OK.tint (hc : C.OK) (π) : (C.tint π).OK :=
  fun a θ => (π a θ).injective.comp (hc a θ)

lemma OK.align (hc : C.OK) (hc' : C'.OK) : ∃ π, C.tint π = C' := by
  choose π hπ using fun a θ => Equiv.Perm.exists_extending_pair _ _ (hc a θ) (hc' a θ)
  refine ⟨π, funext fun a => Paint.ext ?_⟩
  exact funext fun θ => funext (hπ a θ)

/-- Capacity for a canonical paint. -/
def Room (g n k : ℕ) : Prop :=
  ∀ a, (k+1) * T g n + 1 ≤ copies g n a

lemma exists_ok (h : Room g n k) : ∃ C : Paints g n k, C.OK := by
  have e (a) : Nonempty (Port g n k ↪ Copy g n a) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Copy, Port, Dock, Pos] using h a)
  exact ⟨fun a => ⟨fun _ => (e a).some⟩, fun a _ => (e a).some.injective⟩

end Paints

/-! ### Book -/

abbrev Key (r : Run g n k) (a : Ax g) :=
  Option (Dock g n k × Fin (r.L a + 1))

structure Book (r : Run g n k) where
  copy : ∀ a, Θ n → Key r a ↪ Copy g n a

namespace Book
variable {r : Run g n k} (B : Book r)

def tint (π : Tint g n) : Book r :=
  ⟨fun a θ => (B.copy a θ).trans (π a θ).toEmbedding⟩

def Room (r : Run g n k) : Prop :=
  ∀ a, (k+1) * T g n * (r.L a + 1) + 1 ≤ copies g n a

lemma nonempty (h : Room r) : Nonempty (Book r) := by
  have e (a) : Nonempty (Key r a ↪ Copy g n a) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Copy, Key, Dock, Pos] using h a)
  exact ⟨⟨fun a _ => (e a).some⟩⟩

/-! ### Rotation -/

def portOf (i : Lane g n k) : Dock g n k :=
  (i.1.castSucc, i.2.2)

/-- Dock at which a lane is tested as a function of the rotation offset. -/
def dock (i : Lane g n k) (o : Pos g n) : Dock g n k :=
  (i.1.castSucc, i.2.2 + o)

/-- Undo the rotation. -/
def unrot (o : Pos g n) (d : Dock g n k) : Dock g n k :=
  (d.1, d.2 - o)

lemma unrot_injective (o : Pos g n) : Function.Injective (unrot (k := k) o) :=
  fun _ _ h =>
    let e := congrArg Prod.fst h
    Prod.ext e (sub_left_inj.mp (congrArg Prod.snd h))

lemma unrot_dock (i : Lane g n k) (o : Pos g n) : unrot o (dock i o) = portOf i := by
  simp [unrot, dock, portOf]

lemma ext {i i' : Lane g n k} (h : i.2.1 = i'.2.1) (h' : portOf i = portOf i') : i = i' :=
  let e := congrArg Prod.snd h'
  Prod.ext (Fin.castSucc_injective _ (congrArg Prod.fst h')) (Prod.ext h e)

/-! ### Leaf assignment -/

variable (l : r.Leaf) (f : Factor g n) (a : Ax g)

def cand (d : Dock g n k) (θ : Θ n) : Fin (r.L a + 1) :=
  if h : d.1.val < k then
    l.traj a (⟨d.1.val, h⟩, θ, (unrot f.2 d).2) f.1
  else Fin.last _

def test (d : Dock g n k) (θ : Θ n) : Key r a :=
  some (unrot f.2 d, cand l f a d θ)

def target : Key r a :=
  some (portOf (l.win a).1, (l.win a).2.castSucc)

def star (θ : Θ n) : Key r a :=
  if θ = (l.win a).1.2.1 then target l a else none

def paints : Paints g n k :=
  fun a => ⟨fun θ q =>
    B.copy a θ ((Equiv.swap none (star l a θ))
      (q.bind (fun d => test l f a d θ)))⟩

def picks (w : r.Batch) : Picks g n k :=
  fun a => ((w.2 a).1.1, (w.2 a).1.2.1)

/-- The rig for a leaf at a factor. -/
def rigs : Rigs g n k :=
  fun a => ⟨B.paints l f a, picks l.1 a, fun d θ => (θ, B.copy a θ (test l f a d θ))⟩

lemma paints_tint (π : Tint g n) :
    (B.tint π).paints l f = (B.paints l f).tint π :=
  rfl

lemma win : (B.rigs l f a).win =
    ((l.win a).1.2.1, B.copy a (l.win a).1.2.1 (target l a)) := by
  change ((l.win a).1.2.1, B.copy a (l.win a).1.2.1
      (Equiv.swap none (star l a (l.win a).1.2.1) none)) = _
  rw [Equiv.swap_apply_left, star, ite_eq_left rfl]

/-- Labels for target cells are common across all factors. -/
def labels : Labels g n := fun a =>
  ((l.win a).1.2.1, B.copy a (l.win a).1.2.1 (target l a))

lemma win_eq : (B.rigs l f).win = B.labels l := funext (B.win l f)

lemma test_inj (θ : Θ n) {d d'} (h : test l f a d θ = test l f a d' θ) : d = d' :=
  unrot_injective _ (congrArg Prod.fst (Option.some.inj h))

lemma paints_ok : (B.paints l f).OK := by
  intro a θ x y h
  have e := (Equiv.swap ..).injective ((B.copy a θ).injective h)
  rcases x with _|d <;> rcases y with _|d'
  · rfl
  · cases e
  · cases e
  · exact congrArg some (test_inj l f a θ e)

lemma mark (d θ) :
    (B.rigs l f a).paint.mark d θ =
      (θ, B.copy a θ (Equiv.swap none (star l a θ) (test l f a d θ))) :=
  rfl

lemma star_hit {d θ} (h : test l f a d θ = star l a θ) :
    (B.rigs l f a).test d θ = (B.rigs l f a).win ∧ d.1 = (B.rigs l f a).block := by
  rw [star] at h
  split at h
  next he =>
    constructor
    · rw [win]
      change (θ, B.copy a θ (test l f a d θ)) = _
      rw [h, he]
    · have := congrArg Prod.fst (congrArg Prod.fst (Option.some.inj h))
      exact this
  next => cases h

lemma mark_test {d θ} (h : test l f a d θ ≠ star l a θ) :
    (B.rigs l f a).paint.mark d θ = (B.rigs l f a).test d θ := by
  rw [mark, Equiv.swap_apply_of_ne_of_ne (show test l f a d θ ≠ none from Option.some_ne_none _) h]
  rfl

lemma valid : (B.rigs l f).Valid := by
  intro a
  refine ⟨B.paints_ok l f a, fun d θ => ?_⟩
  by_cases h : test l f a d θ = star l a θ
  · exact Or.inr (B.star_hit l f a h)
  · exact Or.inl (B.mark_test l f a h).symm

/-! ### Lane label -/

def probe (i : Lane g n k) : Lab g n a :=
  (B.rigs l f a).test (dock i f.2) i.2.1

lemma probe_eq (i) :
    B.probe l f a i = (i.2.1, B.copy a i.2.1 (some (portOf i, l.traj a i f.1))) := by
  change (i.2.1, B.copy a i.2.1 (test l f a _ _)) = _
  rw [test, cand, unrot_dock, dite_eq_left (show (dock i f.2).1.val < k from i.1.isLt)]
  rfl

lemma probe_injective : Function.Injective (B.probe l f a) := by
  intro i j h
  rw [probe_eq, probe_eq, Prod.mk.injEq] at h
  obtain ⟨he,h⟩ := h
  rw [he] at h
  exact ext he (congrArg Prod.fst (Option.some.inj ((B.copy a _).injective h)))

lemma probe_win (i) :
    B.probe l f a i = (B.rigs l f a).win ↔ r.hit l a i f.1 := by
  rw [probe_eq, win, target, Prod.mk.injEq]
  constructor
  · rintro ⟨he,h⟩
    rw [he] at h
    obtain ⟨e,e'⟩ := Prod.mk.inj (Option.some.inj ((B.copy a _).injective h))
    exact ⟨ext he e, e'⟩
  · rintro ⟨rfl,h⟩
    rw [h]
    exact ⟨rfl,rfl⟩

/-! ### Causality -/

variable {l a} {m : r.Leaf}

private lemma star_congr (h : l.win a = m.win a) (θ) : star l a θ = star m a θ := by
  simp only [star, target, h]

private lemma test_congr {d : Dock g n k}
    (h : ∀ i : Lane g n k, i.1.castSucc = d.1 → l.traj a i f.1 = m.traj a i f.1)
    (θ) : test l f a d θ = test m f a d θ := by
  unfold test cand
  split
  · rw [h _ rfl]
  · rfl

private lemma pick_congr (h : l.win a = m.win a) :
    (B.rigs l f a).pick = (B.rigs m f a).pick :=
  congrArg (fun x => (x.1.1, x.1.2.1)) h

lemma same (h : r.Same l m a) : B.rigs l f a = B.rigs m f a := by
  have e (d θ) : test l f a d θ = test m f a d θ := test_congr f (by rw [h.traj]; simp) θ
  refine Rig.ext (Paint.ext ?_) (B.pick_congr f h.win) ?_
  · simp only [rigs, paints, star_congr h.win, e]
  · simp only [rigs, e]

lemma rigs_eq (hw : l.win = m.win) (ht : l.traj = m.traj) : B.rigs l f = B.rigs m f :=
  funext fun a => B.same f ⟨congrFun hw a, congrFun ht a⟩

lemma entry (h : r.Entry l m a) : Agree a.val (B.rigs l f) (B.rigs m f) :=
  fun c hc => B.same f (h.prev c hc)

lemma matches_at {b : Fin k} (h : r.Ready l m a b f.1) :
    (B.rigs l f a).Match (B.rigs m f a) b.castSucc := by
  constructor
  · intro j hj o θ
    have e : test l f a (j,o) θ = test m f a (j,o) θ := by
      refine test_congr f (fun i hi => congrFun (h.earlier i ?_) _) _
      exact (show i.1.castSucc < b.castSucc from hi.symm ▸ hj)
    by_cases hw : l.win a = m.win a
    · rw [mark, mark, star_congr hw, e]
    rw [B.mark_test, B.mark_test]
    · simp only [rigs, e]
    · intro hs
      have hb := (B.star_hit m f a hs).2
      exact hw (h.win (Or.inr ((show (B.rigs m f a).block < b.castSucc from hb ▸ hj))))
    · intro hs
      have hb := (B.star_hit l f a hs).2
      exact hw (h.win (Or.inl ((show (B.rigs l f a).block < b.castSucc from hb ▸ hj))))
  · intro hb
    have hw := h.win hb
    rw [Rig.block, Rig.block, B.pick_congr f hw, win, win, target, target, hw]
    exact ⟨rfl,rfl⟩
  · intro o θ
    have e : test l f a (b.castSucc,o) θ = test m f a (b.castSucc,o) θ :=
      test_congr f (fun i hi => h.here i (Fin.castSucc_injective _ hi)) θ
    simp only [rigs, e]

end Book
end OAI.NumberTheory.Langlands.Search.Tile
