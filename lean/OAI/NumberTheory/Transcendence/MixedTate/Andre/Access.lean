module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.Motive
public import OAI.NumberTheory.Transcendence.Groups.RSys.Tate

/-!
# Inputs from gauge, transcendence and positivity

A reader allows one to test morphisms on pieces for André systems
solely on multiplicative operations: every period jump over the
algebraic numbers is already such an operation.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry Matrix

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre

open Groups

class Access : Prop where
  via : ∃ r : RSys.Gen qbar Op → Op,
    RSys.Reads r aTate aTate ∧
    ∀ {X : SP} {i : ℤ} {n : Type} [DecidableEq n] [Fintype n] (f : Frame X i n),
      RSys.Reads r f.plain f.plain

/-- Genericity for one abelian variety together with Tate. -/
def SingleGeneric : Prop :=
  ∀ {A : AGp (Sp qbar)} (av : A.AbVar)
      {n : Type} [DecidableEq n] [Fintype n] (f : Frame (SP.av av) 1 n),
      (f.plain.dual.sum aTate).Generic

variable [Access]
  {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  {X : SP} {i : ℤ}

def Access.reader := Access.via.choose

lemma readTate : RSys.Reads Access.reader aTate aTate :=
  Access.via.choose_spec.1

lemma Frame.read (f : Frame X i n) : RSys.Reads Access.reader f.plain f.plain :=
  Access.via.choose_spec.2 f

lemma Frame.read_piece (f : Frame X i n) (j : ℤ) :
    RSys.Reads Access.reader (f.piece j) (f.piece j) :=
  f.read.tateTwist readTate j

lemma hom_of_read {A : ASys n} {B : ASys m}
    (a : RSys.Reads Access.reader A A)
    (b : RSys.Reads Access.reader B B)
    {f : Matrix m n ℂ}
    (hf : IsRationalPoint ℚ f)
    (e : ∀ g, f * (A.T g).val = (B.T g).val * f) :
    A.IsHom B f :=
  RSys.isHom_iff_gen.mpr ⟨hf, fun i => by rw [← a.read, ← b.read, e]⟩

end OAI.NumberTheory.Transcendence.MixedTate.Andre
