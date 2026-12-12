module

public import OAI.NumberTheory.Transcendence.Schanuel.ModeTests.HeightBounds

/-! # Arithmetic traces on PP presentations (§K5)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Presentation Matrix Classical

/-- RowTest over conditioning and output rows. -/
structure Trace (X : Type) where
  K : Type
  [fintype : Fintype K]
  rows : RowTest (K ⊕ X)

attribute [instance] Trace.fintype

variable {X Y : Type}

namespace Trace

@[implicit_reducible]
def eval (t : Trace X) (σ : Places.Arch) : PP X where
  K := t.K
  gen := t.rows.eval σ

@[implicit_reducible]
def leaf (r : RowTest X) : Trace X where
  K := Empty
  rows := r.rows _ (Equiv.emptySum _ _).injective

lemma eval_leaf (r : RowTest X) (σ : Places.Arch) :
    (leaf r).eval σ = (r.eval σ).pp := rfl

@[implicit_reducible]
def cond (t : Trace X) : RowTest t.K :=
  t.rows.rows _ Sum.inl_injective

lemma eval_cond (t : Trace X) (σ : Places.Arch) :
    t.cond.eval σ = (t.eval σ).cond := rfl

@[implicit_reducible]
def reindex (t : Trace X) (e : X ≃ Y) : Trace Y where
  K := t.K
  rows := t.rows.rows _ ((Equiv.refl _).sumCongr e.symm).injective

lemma eval_reindex (t : Trace X) (e : X ≃ Y) (σ : Places.Arch) :
    (t.reindex e).eval σ = (t.eval σ).reindex e := rfl

variable {R : Bool → Type}

@[implicit_reducible]
def sigma (ts : ∀ i, Trace (R i)) : Trace (Sigma R) where
  K := Σ i, (ts i).K
  rows := (RowTest.sigma (fun i => (ts i).rows)).rows _ (Equiv.sigmaSumDistrib _ _).symm.injective

lemma eval_sigma (ts : ∀ i, Trace (R i)) (σ : Places.Arch) :
    (sigma ts).eval σ = PP.sigma (fun i => (ts i).eval σ) := by
  simp only [sigma, eval, RowTest.eval_rows, RowTest.eval_sigma]
  rfl

@[implicit_reducible]
def sides (t : Trace X) (s : Trace Y) (i : Bool) : Trace (bif i then Y else X) :=
  Bool.rec (motive := fun i => Trace (bif i then Y else X)) t s i

@[implicit_reducible]
def sum (t : Trace X) (s : Trace Y) : Trace (X ⊕ Y) :=
  (sigma (sides t s)).reindex (Equiv.sumEquivSigmaBool X Y).symm

lemma eval_sum (t : Trace X) (s : Trace Y) (σ : Places.Arch) :
    (t.sum s).eval σ = (t.eval σ).sum (s.eval σ) := by
  rw [sum, eval_reindex, eval_sigma,
    show (fun i => (sides t s i).eval σ) = PP.sides (t.eval σ) (s.eval σ) from by
      funext i; cases i <;> rfl]
  rfl

@[implicit_reducible]
def fiber [Fintype X] (t : Trace (X ⊕ Y)) : Trace Y where
  K := t.K ⊕ X
  rows := t.rows.rows _ (Equiv.sumAssoc ..).injective

lemma eval_fiber [Fintype X] (t : Trace (X ⊕ Y)) (σ : Places.Arch) :
    t.fiber.eval σ = (t.eval σ).fiber := rfl

@[implicit_reducible]
def push [Fintype X] (t : Trace X) (M : Matrix Y X ℂ) (h : Surj M) : Trace Y where
  K := t.K
  rows := t.rows.push (fromBlocks 1 0 0 M) (Surj.one.blocks h)

end Trace

def Fixed (M : Matrix Y X ℂ) : Prop := ∀ σ : Places.Arch, ∀ i j, σ (M i j) = M i j

lemma Fixed.blocks {M : Matrix Y X ℂ} (h : Fixed M) (A : Type) [DecidableEq A] :
    Fixed (fromBlocks (1 : Matrix A A ℂ) 0 0 M) := by
  rintro σ (i|i) (j|j) <;> simp [one_apply, h σ]

namespace Trace

lemma eval_push [Fintype X] (t : Trace X) {M : Matrix Y X ℂ} (h : Surj M)
    (hf : Fixed M) (σ : Places.Arch) :
    (t.push M h).eval σ = (t.eval σ).push M h := by
  simp only [eval, push, RowTest.eval_push _ _ _ σ (hf.blocks _ σ)]
  rfl

variable [Fintype X] [Fintype Y]

/-- Trace validity, including site count cap N. -/
structure OK (t : Trace X) (μ : Places.Law) (N : ℕ) (d e c : ℝ) : Prop where
  valid : t.rows.Valid μ d e c
  sites : t.rows.g.portLayout.sites.card ≤ N

variable {μ : Places.Law} {N : ℕ} {d e c : ℝ}

lemma ok_leaf {r : RowTest X} (hr : r.Valid μ d e c) (hn : r.g.portLayout.sites.card ≤ N) :
    (leaf r).OK μ N d e c :=
  ⟨hr.rows .., hn⟩

namespace OK

variable {t : Trace X}

lemma mono (h : t.OK μ N d e c) {N' d' e' c'} (hn : N ≤ N') (hd : d ≤ d') (he : e ≤ e')
    (hc : c ≤ c') : t.OK μ N' d' e' c' :=
  ⟨h.valid.mono hd he hc, h.sites.trans hn⟩

lemma cond (h : t.OK μ N d e c) : t.cond.Valid μ d e c := h.valid.rows ..

lemma reindex (h : t.OK μ N d e c) (f : X ≃ Y) : (t.reindex f).OK μ N d e c :=
  ⟨h.valid.rows .., h.sites⟩

lemma fiber {t : Trace (X ⊕ Y)} (h : t.OK μ N d e c) : t.fiber.OK μ N d e c :=
  ⟨h.valid.rows .., h.sites⟩

lemma push (h : t.OK μ N d e c) {M : Matrix Y X ℂ} (hM : Surj M)
    (hf : Fixed M) {b} (hm : HeightBound μ b M) :
    (t.push M hM).OK μ N d e ((1+b)+c) := by
  refine ⟨?_, h.sites⟩
  simpa only [Trace.push,zero_add] using
    h.valid.push _ (Surj.one.blocks hM) (hf.blocks _) (HeightBound.one.blocks hm)

lemma sigma {R : Bool → Type} [∀ i, Fintype (R i)] (ts : ∀ i, Trace (R i))
    (h : ∀ i, (ts i).OK μ N d e c) :
    (sigma ts).OK μ (2*N) (RowTest.overhead N*d) (5*e) (1+(c+c)) :=
  ⟨(RowTest.valid_sigma (fun i => (ts i).rows) (fun i => (h i).valid)
    (fun i => (h i).sites)).rows ..,
    RowTest.sites_sigma _ (fun i => (h i).sites)⟩

lemma sum {s : Trace Y} (h : t.OK μ N d e c) (k : s.OK μ N d e c) :
    (t.sum s).OK μ (2*N) (RowTest.overhead N*d) (5*e) (1+(c+c)) := by
  let : ∀ i : Bool, Fintype (bif i then Y else X)
    | false => inferInstanceAs (Fintype X)
    | true => inferInstanceAs (Fintype Y)
  exact (sigma (sides t s) (by rintro (_|_); exact h; exact k)).reindex _

end OK

end Trace

/-! ## Elementary paid row operations -/

variable [Fintype X] [Fintype Y]

lemma HeightBound.zero {μ} : HeightBound μ 0 (0 : Matrix Y X ℂ) := MatrixHeight.MeanBound.zero

lemma HeightBound.mono {μ b c} {M : Matrix Y X ℂ} (h : HeightBound μ b M) (hle : b ≤ c) :
    HeightBound μ c M := MatrixHeight.MeanBound.mono h hle

structure CanPush (M : Matrix Y X ℂ) : Prop where
  fixed : Fixed M
  cash (μ) : HeightBound μ 3 M

def CanPull (M : Matrix Y X ℂ) : Prop := ∃ s : Split M, CanPush s.mat

lemma CanPush.codiag (X : Type) [Fintype X] [DecidableEq X] :
    CanPush (fromCols (1 : Matrix X X ℂ) (1 : Matrix X X ℂ)) where
  fixed := by rintro σ i (j|j) <;> simp [one_apply]
  cash _ := (HeightBound.one.cols HeightBound.one).mono (by norm_num)

lemma CanPush.rows [DecidableEq X] {f : Y → X} (hf : Function.Injective f) :
    CanPush ((1 : Matrix X X ℂ).submatrix f id) where
  fixed := by intro σ i j; simp [one_apply]
  cash _ := (HeightBound.one.submatrix hf Function.injective_id).mono (by norm_num)

lemma CanPull.diag (X : Type) [Fintype X] [DecidableEq X] :
    CanPull (fromRows (1 : Matrix X X ℂ) (1 : Matrix X X ℂ)) := by
  let A : Matrix (X ⊕ X) (X ⊕ X) ℂ := fromBlocks (-1) 1 0 1
  have h : Function.Involutive A.mulVec := by
    intro v
    rw [mulVec_mulVec, show A * A = 1 from by simp [A, fromBlocks_multiply], one_mulVec]
  have hc : CanPush A := by
    constructor
    · rintro σ (i|i) (j|j) <;> simp [A,one_apply]
    · intro μ
      rw [show A = fromRows (fromCols (-1) 1) (fromCols 0 1) from by
        ext (i|i) (j|j) <;> rfl]
      exact ((HeightBound.one.neg.cols HeightBound.one).rows (HeightBound.zero.cols HeightBound.one)).mono (by norm_num)
  refine ⟨⟨X,A,h.surjective,h.injective,?_⟩,hc⟩
  intro v
  rw [fromRows_mulVec, one_mulVec, show A = fromBlocks (-1) 1 0 1 from rfl,
    fromBlocks_mulVec]
  simp [PP.pad,neg_mulVec]

lemma CanPull.cols [DecidableEq Y] {f : X → Y} (hf : Function.Injective f) :
    CanPull ((1 : Matrix Y Y ℂ).submatrix id f) := by
  let J := {y // y ∉ Set.range f}
  let e : J ⊕ X ≃ Y := (Equiv.sumComm ..).trans <|
    ((Equiv.ofInjective f hf).sumCongr (.refl J)).trans (Equiv.Set.sumCompl _)
  have q (x) : e (.inr x) = f x := rfl

  let A := (1 : Matrix Y Y ℂ).submatrix e id
  have act (v) (j) : (A *ᵥ v) j = v (e j) := by simp [A, mulVec, dotProduct, one_apply]
  refine ⟨⟨J,A,Surj.one.rows e.injective,?_,?_⟩,CanPush.rows e.injective⟩
  · intro v w eq
    ext y
    obtain ⟨j,rfl⟩ := e.surjective y
    rw [← act v j, ← act w j, eq]
  · intro v
    ext (j|x) <;> rw [act] <;>
      simp [mulVec, dotProduct, one_apply, PP.pad, ← q]

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests
