module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Wired

/-!
# Pool kernel splits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac Classical
open Shadow

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
  {P : Pool W.Live} {d : Model k P}

namespace Wires.Frame

variable {R : Type}

/-- Two live children, realized simultaneously on chosen words. -/
structure Block (P : Pool W.Live) where
  u : P.Word
  v : P.Word
  w : P.Word
  ker : Corner u.obj v.obj
  quot : Corner u.obj w.obj
  total : ker.e + quot.e = aid u.obj

abbrev Block.fork (B : Block P) : Fork B.u.obj :=
  ⟨B.v.obj, B.w.obj, B.ker, B.quot, B.total⟩

/-- Split two new realizations off the kernel and quotient. For any requested
finite support, the three realizations are related there by a strict fork split.
Some countable set supports all interference. -/
structure Splits (F : W.Frame d) (ρ : R → d.R) (b : R) (σ τ : R → d.R) : Prop where
  joint (s : Finset P.I) :
    ∃ (B : Block P), ∃ f, s ⊆ B.u.rows ∧ ρ b = F.put B.u f ∧ B.fork.IsKernel f ∧
      B.fork.Valid (fun _ _ => W.score.Strict) ∧
      ∀ x, ρ x ∈ d.onWord s → ∃ g, ρ x = F.put B.u g ∧
        σ x = F.put B.v (B.ker.read g) ∧ τ x = F.put B.w (B.quot.read g)
  sparse : ∃ J : Set P.I, J.Countable ∧
    ∀ (s : Finset P.I), Disjoint ↑s J →
      ∀ x, ρ x ∈ d.onWord s → σ x = ρ x ∧ τ x = ρ x

/-- Nontrivial kernel splits are available. -/
def Splittable (F : W.Frame d) (s : Scores A d.R) : Prop :=
  ∀ {R : Type} [CommRing R] [Algebra k R] (ρ : R →ₐ[k] d.R) (b : R),
    s.rat (ρ b) → 0 < s.rank (ρ b) → s.rank (ρ b) < 1 →
      ∃ (σ τ : R →ₐ[k] d.R), F.Splits ρ b σ τ
