module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Book.Pair

/-!
# Sessions

A session is an actual state realizing a finite book at its basepoint.
Its scene mass is normalized to 1. Thus the cut evaluation on that
session has exactly the template mass at this basepoint. Any smaller
book can play there. Sessions pair to sessions.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d l : Machine D.P} {E F : N} {A B : Shape} {ι κ τ : Type}

structure Session (g : Gallery D) (ι : Type) where
  stage : Machine D.P
  b : Book g ι stage
  scene : Machine D.P
  run : stage.Emb scene
  here : D.At run b.X
  total : D.S.total scene = 1

namespace Session
variable {g : Gallery D} (s : Session g ι) (t : Session g κ)

/-- The book can be read at s. -/
def Sees (b : Book g ι m) : Prop := b.support ⊆ s.b.support

abbrev pair : Session g (ι ⊕ κ) where
  stage := s.stage.pair t.stage
  b := s.b.pair t.b
  scene := s.scene.pair t.scene
  run := s.run.pair t.run
  here := by rw [Book.X_pair]; exact s.here.pair t.here
  total := by rw [D.S.total_pair D.scene, s.total, t.total, mul_one]

abbrev one (g : Gallery D) (ι : Type) : Session g ι where
  stage := Panel D.P .one
  b := .empty g ι
  scene := Panel D.P .one
  run := .refl _
  here := ⟨D.green_panel _, D.free_iso (.refl _), Matrix.ext fun i => Empty.elim i⟩
  total := by
    rw [Scene.total, D.scene.empty, Sb.rk_top]
    change len N (tUnit N ⊗ₒ tUnit N) = _
    rw [len_tObj, len_tUnit, mul_one]

variable {s t}

namespace Sees

variable {b : Book g ι m} {c : Book g κ n}

lemma self (s : Session g ι) : s.Sees s.b := Set.Subset.rfl

lemma mono {b' : Book g ι d} (h : s.Sees b) {i} (hi : b'.Into b i) : s.Sees b' :=
  hi.support.trans h

def step (h : s.Sees b) : m.Emb s.stage := (Book.exists_into h).choose

lemma into (h : s.Sees b) : b.Into s.b h.step := (Book.exists_into h).choose_spec

/-- To read a rule T as `T _ h.showing`. -/
def showing (h : s.Sees b) : m.Emb s.scene := h.step.trans s.run

lemma showing_eq (h : s.Sees b) {j} (hj : b.Into s.b j) : h.showing = j.trans s.run :=
  congrArg (·.trans s.run) (h.into.eq hj)

lemma here (h : s.Sees b) : D.At h.showing b.X :=
  h.into.X ▸ s.here.restrict h.into.free

lemma showing_mono {b' : Book g ι d} (h : s.Sees b) {i} (hi : b'.Into b i) :
    (h.mono hi).showing = i.trans h.showing :=
  (h.mono hi).showing_eq (hi.trans h.into)

lemma left (h : s.Sees b) (t : Session g κ) : (s.pair t).Sees (b.reindex .inl) :=
  ((h.into.reindex .inl).trans (s.b.left t.b)).support

lemma right (h : t.Sees c) (s : Session g ι) : (s.pair t).Sees (c.reindex .inr) :=
  ((h.into.reindex .inr).trans (s.b.right t.b)).support

lemma pair (h : s.Sees b) (k : t.Sees c) : (s.pair t).Sees (b.pair c) :=
  (h.into.pair k.into).support

lemma showing_left (h : s.Sees b) (t : Session g κ) :
    (h.left t).showing = h.showing.trans (.left ..) :=
  (h.left t).showing_eq ((h.into.reindex .inl).trans (s.b.left t.b))

lemma showing_right (h : t.Sees c) (s : Session g ι) :
    (h.right s).showing = h.showing.trans (.right ..) :=
  (h.right s).showing_eq ((h.into.reindex .inr).trans (s.b.right t.b))

end Sees
end Session
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
