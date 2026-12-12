module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactOrigin
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactMark
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactIdentification


@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Matrix Deep

/-- The kernel journey, arithmetic data. -/
structure Back (B : L.Base) (n F : Type)
    [DecidableEq n] [Fintype n] [DecidableEq F] [Fintype F] where
  H : Journey B F
  sub : Lift B F
  total : Lift B (F ⊕ n)
  quotient : Lift B n

/-! ## Measurement data -/

section

variable [EtaleAnFacts]
variable {B : L.Base} {n F I : Type} [DecidableEq n] [Fintype n]
  [DecidableEq F] [Fintype F] [Fintype I]

/-- Actual measurement data on base B, in a strong form.
* The exact sequence is standard in lattice coordinates indexed by
  F, F ⊕ n, n; also standard in the given de Rham frames.
* The quotient uses V, in a specified Betti basis giving the lattice,
  and with constant connection in the given de Rham basis.
* `Whole` includes geometric systems in these frames at all algebraic
  points, arithmetic étale monodromy on these lattices, etc.
* Readers and writers indexed by I. -/
structure Actual (pp : PP) (V : Sys ⊥ n) (R : Ribbon B n F I)
    (H : Back B n F) : Prop where
  geometric : Geometric pp ⊥ V
  sub : Whole pp H.H R.N.toBlocks₁₁ H.sub
  total : Whole pp R.E R.N H.total
  quotient : Whole pp (constant B V.P R.basis) 0 H.quotient
  constant_lift : H.quotient.Constant V R.basis
  inclusion : (first B F n).Morphism
    H.H (finiteConn B R.N.toBlocks₁₁) H.sub R.E (finiteConn B R.N) H.total
  projection : (last B F n).Morphism R.E (finiteConn B R.N) H.total
    (constant B V.P R.basis) (finiteConn B 0) H.quotient
  /-- Embedding of E (thus of H) in geometric hosts. -/
  origin : ∃ D f, R.Hosts D f ∧
    ∀ i, ∃ L, (D i).TrueOrigin pp L ∧
      (f i).Morphism R.E (finiteConn B R.N) H.total
        (D i).satellite (D i).connection L
  spans : R.Spans
  fixed : R.CuspFixed
  sections : R.HorizontalSections
  disk : R.Disk H.total

/-! ## Inverse images -/

variable {m : Type} [DecidableEq m] [Fintype m]

local notation "cc" => algebraMap ℚ ℂ

/-- The new data are the inverse image along b in every realization.
Use `Z.Fits`, so in the new quotient lattice bases b has integral
matrix Z.push with a left inverse (so the inverse image is taken with
saturated lattices).

In detail: the map on extensions acts on the quotient by Z.push
on lattices, and by the de Rham map d on de Rham. It acts by identity
on the unchanged kernels. Thus it identifies the new extension with
the inverse image. Readers restrict and writers are unchanged
(`limitQuotient`); hence so do their germ data. -/
def InverseImage (V : Sys ⊥ n) (R : Ribbon B n F I) (H : Back B n F)
    (V' : Sys ⊥ m) (R' : Ribbon B m F I) (H' : Back B m F)
    (b : Matrix n m ℚ) (Z : Subbasis m n) : Prop :=
  R'.toFront = R.toFront.limitQuotient Z ∧
  R'.N.toBlocks₁₁ = R.N.toBlocks₁₁ ∧ H'.H = H.H ∧ H'.sub = H.sub ∧
  ∃ d : Matrix n m ℚ, V.P.val * b.map cc = d.map cc * V'.P.val ∧
    (includeBoth B F Z d).Morphism
      R'.E (finiteConn B R'.N) H'.total R.E (finiteConn B R.N) H.total

end

/-! ## Statement -/

local notation "cc" => algebraMap ℚ ℂ

structure Complete [EtaleAnFacts] (pp : PP) : Prop where
  target {n : Type} [DecidableEq n] [Fintype n] (V : Sys ⊥ n)
      (h : MeasurementTarget pp V) :
    ∃ (B : L.Base) (F I : Type) (_ : DecidableEq F) (_ : Fintype F) (_ : Fintype I),
      ∃ R : Ribbon B n F I, ∃ H, Actual pp V R H
  /-- Specified Betti data, for any choices of common base and
  saturation. -/
  specified {n : Type} [DecidableEq n] [Fintype n] (V : Sys ⊥ n)
      {k : ℕ} (S : Fin k → Setup) (X b) (h : MeasurementData pp V S X b)
      (B : L.Base) (l : Suitable B S) (Z) (z : Subbasis.Fits Z b 1) :
    ∃ R H, Actual pp V R H ∧ R.toFront = blueprint S l Z
  inverse_image {B : L.Base} {n F I : Type} [DecidableEq n] [Fintype n]
      [DecidableEq F] [Fintype F] [Fintype I] (V : Sys ⊥ n)
      (R : Ribbon B n F I) (H) (hr : Actual pp V R H)
      {m : Type} [DecidableEq m] [Fintype m] (V' : Sys ⊥ m) (b : Matrix n m ℚ)
      (hb : V'.IsHom V (b.map cc)) (Z) (z : Subbasis.Fits Z b R.basis) :
    ∃ R' H', Actual pp V' R' H' ∧ InverseImage V R H V' R' H' b Z
  suitable {k : ℕ} (S : Fin k → Setup) : ∃ B, Suitable B S
  saturation {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
      (b : Matrix n m ℚ) (hb : Function.Injective (b.map cc).mulVec)
      (G : GL n ℚ) : ∃ Z, Subbasis.Fits Z b G
  identification (B : L.Base) : Identification B

def Result (pp : PP) : Prop :=
  ∃ _ : EtaleAnFacts, Complete pp

end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
