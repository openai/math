module

public import OAI.NumberTheory.Transcendence.Geo.Proj.RelMat
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NSegre

/-! # Identification theorems for motivated classes -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre

open Betti

namespace SP

/-- Allowed polarities come from projective embeddings; there are enough
Segre polarities. In particular one can fix X's embedding once and for all
and use only Segre polarities, choosing one normalization per embedding. -/
structure Enough (X : SP) (allowed : (Y : SP) → (X.prod Y).H ℚ 2 → Prop) : Prop where
  valid (Y : SP) (P : (X.prod Y).H ℚ 2) :
    allowed Y P → ∃ e, Emb.Polarity e P
  segre (Y : SP) (f : Y.Emb) :
    ∃ (e : X.Emb) (P : (X.prod Y).H ℚ 2),
      allowed Y P ∧ (e.segre f).Polarity P

end SP

open SP

structure MotivatedIdentification : Prop where
  embedding (X : SP) : Nonempty X.Emb
  finite (X : SP) (i : ℤ) : Module.Finite ℚ (X.H ℚ i)
  rank (ι : Type) [Finite ι] [Nonempty ι] :
    Module.finrank ℚ ((projectiveSpace ι).H ℚ 2) =
      if Nat.card ι ≤ 1 then 0 else 1
  plane (ι κ : Type) [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]
    (e : ι ↪ κ) (h : Nat.card κ = Nat.card ι + 1) (x : (projectiveSpace κ).H ℚ 2) :
    IsPush (X := projectiveSpace ι) (Y := projectiveSpace κ) (PSpace.relEmb (Sp qbar) e)
      (constClass (projectiveSpace ι).pt (1 : ℚ)) x ↔ x ≠ 0
  polarity (X : SP) (e : X.Emb) : ∃ L, e.Polarity L
  lef (X : SP) (e : X.Emb) (L : X.H ℚ 2) :
    e.Polarity L → (cupOp ℚ X.pt).HardLefschetz X.dim L
  reversal (X : SP) (e : X.Emb) (L : X.H ℚ 2) :
    e.Polarity L → ∀ (c : ℕ → ℕ → ℚ) (i : ℤ), ∃! s, Reversal (i := i) c L s
  trace (X : SP) : Nonempty X.Trace
  duality (X : SP) (i j : ℤ) (h : i + j = 2 * X.dim) (t : X.Trace)
    (φ : X.H ℚ j →ₗ[ℚ] ℚ) :
    ∃! x : X.H ℚ i, ∀ y, t (cupH h x y) = φ y
  classes : CycleBettiBase
  algebraic_support (X : SP) (a : ℕ) (x : X.H ℚ (2*a)) :
    x ∈ X.algebraic (2*a) ↔
      ∃ Z, X.alg.CodimGE a Z ∧ pullH ℚ ((X.alg.complImm Z).an qc) (2*a) x = 0
  algebraic_push (X : SP) (i : ℤ) :
    X.algebraic i =
      Submodule.span ℚ {x | ∃ (Y : SP) (f : Y.alg ⟶ X.alg),
        IsPush f (constClass Y.pt (1 : ℚ)) x}
  span (X : SP) (c : ℕ → ℕ → ℚ) (hc : ∀ n r, r ≤ n → c n r ≠ 0)
    (allowed : (Y : SP) → (X.prod Y).H ℚ 2 → Prop) (i : ℤ) :
    X.Enough allowed → X.motivatedSpan c allowed i = X.motivated i

end OAI.NumberTheory.Transcendence.MixedTate.Andre
