module

public import OAI.NumberTheory.Langlands.GM.NF
public import OAI.NumberTheory.Langlands.GMMatrix
public import OAI.NumberTheory.Langlands.GM.Component
public import OAI.NumberTheory.Langlands.GM.Stable
public import Mathlib.LinearAlgebra.Semisimple

/-!
# Group rationality API
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM


open LAG

variable {n k : Type} [Fintype n] [DecidableEq n] [Field k]

/-- Uniform field for modules and semisimple classes. -/
structure Splits (B : Subfield k) (J : Subgroup (Gl n k)) : Prop where
  stable : Stable B J
  model {V : FRep k J} (hv : V.Algebraic) : Model B V
  steinberg {E : Subfield k} (h : B ≤ E)
      (x : J) (hgen : idComp k J ⊔ Subgroup.zpowers x.val = J)
      (hs : Module.End.IsSemisimple (Matrix.toLin' x.val.val))
      (hchar : ∀ V : FRep k J, V.Algebraic → V.char x ∈ E) :
      ∃ a ∈ idComp k J, Over E (a * x.val * a⁻¹)

theorem Splits.mono {B C : Subfield k} {J : Subgroup (Gl n k)}
    (s : Splits B J) (h : B ≤ C) : Splits C J where
  stable := s.stable.mono h
  model hv := (s.model hv).mono h
  steinberg h' := s.steinberg (h.trans h')

variable [CharZero k]

/-- A tuple rationalizable by simultaneous GL-conjugation can be rationalized
by connected conjugation; one number field enough on such a GL orbit. -/
def Transverse (G : Subgroup (Gl n k)) : Prop :=
  ∀ {ι : Type} [Finite ι] (y : ι → Gl n k) (_ : ∀ i, Over (alg k) (y i)),
    ∃ B, NF B ∧ ∀ z : Gl n k, (∀ i, z * y i * z⁻¹ ∈ G) →
      ∃ a ∈ idComp k G, ∀ i, Over B (a * (z * y i * z⁻¹) * a⁻¹)

structure Rational (B : Subfield k) (G : Subgroup (Gl n k)) : Prop where
  splits {J : Subgroup (Gl n k)} (hj : J ≤ G) (h : idComp k G ≤ J) : Splits B J
  transverse : Transverse G

theorem Rational.mono {B C : Subfield k} {G : Subgroup (Gl n k)}
    (r : Rational B G) (h : B ≤ C) : Rational C G :=
  ⟨fun hj le => (r.splits hj le).mono h, r.transverse⟩

theorem exists_rational {G : Subgroup (Gl n k)}
    (h : ∀ J ≤ G, idComp k G ≤ J → ∃ B, NF B ∧ Splits B J)
    (t : Transverse G) :
    ∃ B, NF B ∧ Rational B G := by
  have := (finite_Icc_idComp (k := k) (G := G)).to_subtype
  obtain ⟨B,hb,f⟩ := NF.collect (fun J : Set.Icc (idComp k G) G => fun B => Splits B J.val)
    (fun J => h J.val J.property.2 J.property.1)
  refine ⟨B,hb,⟨?_,t⟩⟩
  intro J hj le
  obtain ⟨_,h,-,p⟩ := f ⟨J,le,hj⟩
  exact p.mono h

variable (k) in
def RationalAPI : Prop :=
  ∀ {m : Type} [Fintype m] [DecidableEq m]
    {G : Subgroup (Gl m k)}, ZClosed k (G : Set (Gl m k)) → (taut G).Semisimple →
    ∃ z B, NF B ∧ Rational B (changeGrp G z)

end OAI.NumberTheory.Langlands.GM
