module

public import OAI.NumberTheory.Langlands.LatticeModifications.Box
public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.Framed

/-!
# Perturbation operations on framed strings

Definitions and hypotheses for contraction arguments.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {n : ℕ} {E : Type} {P : Profile n E}
  {A R : Type} [CommRing A] [CommRing R] [Algebra A R]

/-- Complete separated filtration. -/
structure CompleteDepth (I : ℝ → Ideal R) : Prop where
  anti : Antitone I
  sep (x : R) : (∀ s : ℝ, 0 < s → x ∈ I s) → x = 0
  complete (s : ℕ → ℝ) (mono : Monotone s) (pos : 0 < s 0)
    (top : ∀ b : ℝ, ∃ m, b ≤ s m)
    (x : ℕ → R) (hx : ∀ m, x (m+1) - x m ∈ I (s m)) :
    ∃ y : R, ∀ m, y - x m ∈ I (s m)

namespace Tags

/-- Hypotheses on `R` for solving near-identity perturbations. -/
structure DepthOK (D : Tags P A R) (I : ℝ → Ideal R) (p : ℝ) : Prop
    extends CompleteDepth I where
  one_lt : 1 < p
  fw {s : ℝ} (hs : 0 < s) : I s ≤ (I (p * s)).comap D.frob

/-- Additional hypotheses on the induced filtration on `A`
for box coordinates. -/
structure BoxOK (D : Tags P A R) (I : ℝ → Ideal R) (p : ℝ) : Prop
    extends DepthOK D I p where
  base : CompleteDepth (fun s => (I s).comap (algebraMap A R))
  jac {s : ℝ} (hs : 0 < s) :
    IsLocalHom (Ideal.Quotient.mk ((I s).comap (algebraMap A R)))


namespace Framed

variable {D : Tags P A R} (I : ℝ → Ideal R)

/-- Positive-depth proximity at the closing solution. -/
def Near (x y : D.Framed) : Prop :=
  ∃ s : ℝ, 0 < s ∧ Gauge.Congr (I s) x.close y.close

/-- Perturb to specified data. Meaningful for trip matrices sufficiently
nearby (positive-depth difference). -/
def moveTo (x : D.Framed) (v : P.VertexData A) : D.Framed := by
  classical
  exact if h : ∃ y : D.Framed, y.data = v ∧ Near I x y then h.choose else x

/-- Perturb by cell coordinates. -/
def perturb (x : D.Framed) (z : P.SliceIdx → A) : D.Framed :=
  x.moveTo I (x.data.shift z)

end Framed
end Tags

namespace Profile

variable {J : ℝ → Ideal A} {d : P.BoxIdx → ℝ}

/-- Coordinates in the given box ideals. -/
def InBox (J : ℝ → Ideal A) (d : P.BoxIdx → ℝ) (z : P.SliceIdx → A) : Prop :=
  ∀ c, z c ∈ J (d (P.outIdx c.1))

variable {z w : P.SliceIdx → A}

lemma inBox_zero : InBox J d (0 : P.SliceIdx → A) :=
  fun _ => Ideal.zero_mem _

lemma InBox.add (h : InBox J d z) (h' : InBox J d w) : InBox J d (z + w) :=
  fun c => Ideal.add_mem _ (h c) (h' c)

lemma InBox.sub (h : InBox J d z) (h' : InBox J d w) : InBox J d (z - w) :=
  fun c => Ideal.sub_mem _ (h c) (h' c)

end Profile
end OAI.NumberTheory.Langlands.LatticeModifications
