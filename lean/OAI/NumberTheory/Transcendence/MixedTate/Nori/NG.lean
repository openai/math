module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.Arithmetic
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Sys
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.TateSys
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPSpec

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MixedTate.NG
open Groups MumfordTate Deep

section
variable (K : IntermediateField ℚ ℂ)
  {L : IntermediateField ℚ ℂ}
  {n : Type} [DecidableEq n] [Fintype n]

abbrev embed := K.val.toRingHom
abbrev System := ASys (embed K) K
abbrev N := IsArNori (embed K) K

variable {K}

abbrev incl (h : K ≤ L) := (IntermediateField.inclusion h).toRingHom

/-- Base change on Nori motives is slot restriction. -/
abbrev base (h : K ≤ L) (X : System K n) : System L n :=
  X.bc (incl h) rfl L

/-- Realization in geometric spaces is slot restriction. -/
abbrev realize (pp : PP) (X : System K n) : Sys K n :=
  X.restrict K ((sysRule pp K).gauges (embed K))

abbrev down [NumberField K] (X : System K n) : System qbar n :=
  base (nf_le_qbar K) X

end

/-- Rational Nori motives as a filtered colimit over number fields. -/
structure Descent : Prop where
  refl {K : IntermediateField ℚ ℂ} (hk : K ≤ qbar)
    {n : Type} [DecidableEq n] [Fintype n] (X : System K n) :
    base le_rfl X = X
  trans {K L E : IntermediateField ℚ ℂ} (h : K ≤ L) (g : L ≤ E)
    {n : Type} [DecidableEq n] [Fintype n] (X : System K n) :
    base g (base h X) = base (h.trans g) X
  injective {K : IntermediateField ℚ ℂ} [NumberField K]
    {n : Type} [DecidableEq n] [Fintype n] (X Y : System K n) (hX : N K X) (hY : N K Y)
    (e : down X = down Y) : X = Y
  descent {n : Type} [DecidableEq n] [Fintype n] (X : System qbar n) (hX : N qbar X) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K)
      (Y : System K n), N K Y ∧ down Y = X
  morphism {K : IntermediateField ℚ ℂ} [NumberField K]
    {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    (X : System K n) (Y : System K m) (hX : N K X) (hY : N K Y) (f : Matrix m n ℂ)
    (hf : (down X).IsHom (down Y) f) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (h : K ≤ L),
      (base h X).IsHom (base h Y) f
  directed (K L : IntermediateField ℚ ℂ) [NumberField K] [NumberField L] :
    ∃ (E : IntermediateField ℚ ℂ) (_ : NumberField E), K ≤ E ∧ L ≤ E
  pair {A B : SchFT qbar} (b : B ⟶ A) [IsClosedImmersion b.hom] :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K)
      (X Y : SchFT K) (y : Y ⟶ X)
      (c : SFT.Cart (Sp.map (incl (nf_le_qbar K))) B Y)
      (d : SFT.Cart (Sp.map (incl (nf_le_qbar K))) A X),
        IsClosedImmersion y.hom ∧ c.Comm d b y

/-- Geometric systems attached to Nori motives (over any algebraic field).
In particular for number fields this gives applicability of theorem G
to their realizations. -/
structure Realization (pp : PP) : Prop where
  geometric {K : IntermediateField ℚ ℂ} (h : K ≤ qbar)
    {n : Type} [DecidableEq n] [Fintype n] (X : System K n) (hX : N K X) :
    GeometricAt pp K (realize pp X)
  compatible {K L : IntermediateField ℚ ℂ} (h : K ≤ L) (hL : L ≤ qbar)
    {n : Type} [DecidableEq n] [Fintype n] (X : System K n) :
    realize pp (base h X) = (realize pp X).base h
  cells {K : IntermediateField ℚ ℂ} (h : K ≤ qbar)
    {X : Cell (SchFT K)} {i : ℤ}
    {n : Type} [DecidableEq n] [Fintype n] (r : X.Frames (embed K) i n) :
    realize pp (r.aSys K) = r.sys pp K
  tate {K : IntermediateField ℚ ℂ} (h : K ≤ qbar) :
    realize pp (aTate (embed K) K) = tateSys.base bot_le
  hodge {K : IntermediateField ℚ ℂ}
    {n : Type} [DecidableEq n] [Fintype n] (X : System K n) :
    (realize pp X).restrict K RI.hod = X.restrict K (hodgeGauge (embed K))

structure Theorem : Prop where
  descent : Descent
  realization (pp : PP) [pp.Spec] : Realization pp

end OAI.NumberTheory.Transcendence.MixedTate.NG
