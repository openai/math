module

public import OAI.NumberTheory.Langlands.AbelLength
public import OAI.NumberTheory.Langlands.ATBasic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi

/-! Page flags in the SFR statement, dual direction. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac
open MeasureTheory ProbabilityTheory

variable {Ω : Type} {r n : ℕ}

abbrev Encoding (Ω : Type) (r n : ℕ) :=
  Ω ≃ (Fin n → Fin r)

def Glued (p q : Encoding Ω r n) (x y : Fin n → ℝ) : Prop :=
  ∀ (t : ℝ) (a b : Ω),
    (∀ i, t ≤ x i → p a i = p b i) ↔ (∀ i, t ≤ y i → q a i = q b i)

def normal (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

variable {C D : Ac}

/-- Cut flags as natural idempotents and joint summands. In this dual variance
the cut designated by the paper is represented as quotient by the kernel
(of the cut idempotent), not by choosing its range as subobject. -/
structure Flags (Ω : Type) (r n : ℕ) (C D : Ac) where
  J : AF C D
  cut : Encoding Ω r n → (Fin n → ℝ) → ℝ → AT J J
  atom {k : ℕ} (p : Encoding Ω r n) (x : Fin k → Fin n → ℝ) (t : Fin k → ℝ)
    (e : Fin k → Bool) : AT J J

namespace Flags

variable [Abel C] [Abel D]

def Summand {J : AF C D} (p : AT J J) : Prop :=
  ∃ (K : AF C D) (pr : AT J K) (incl : AT K J),
    K.Exact ∧ pr.seq incl = p ∧ incl.seq pr = .id _

variable [Measured C] [Measured D]

structure Law (F : Flags Ω r n C D) : Prop where
  exactJ : F.J.Exact
  len_J (X) : len D (F.J X) = len C X
  cut (p x t) : Summand (F.cut p x t)
  compl (p x t) : Summand (AT.id _ - F.cut p x t)
  flags {p q x y s t} (h : Glued p q x y) (hst : s ≤ t) (X) :
    ((F.cut p x s).app X).ker ≤ ((F.cut q y t).app X).ker
  split {k : ℕ} (p) (x : Fin k → Fin n → ℝ) (t) :
    let a := F.atom p x t
    (∀ e, Summand (a e)) ∧
    (Pairwise fun e e' => (a e).seq (a e') = 0) ∧
    ∑ e, a e = AT.id _ ∧
    ∀ i, ∑ e ∈ Finset.univ.filter (fun e => e i = true), a e = F.cut p (x i) (t i)
  refine_atoms {k l : ℕ} (p) (x : Fin k → Fin n → ℝ) (t : Fin k → ℝ)
      (i : Fin l → Fin k) (e : Fin l → Bool) :
    F.atom p (x ∘ i) (t ∘ i) e =
      ∑ d ∈ Finset.univ.filter (fun d => d ∘ i = e), F.atom p x t d
  gaussian {k : ℕ} (p) (x : Fin k → Fin n → ℝ) (t e X) :
    (len D).rk ((F.atom p x t e).app X) =
      len C X * (normal n).real
        {z | ∀ i, t i ≤ ∑ j, z j * x i j ↔ e i = true}

end Flags
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
