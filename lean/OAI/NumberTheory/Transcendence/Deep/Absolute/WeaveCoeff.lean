module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.WeaveCoh
public import OAI.NumberTheory.Transcendence.Geo.Topos.DiagramPairing

/-! Operations defined on coefficients themselves. -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence

variable {I J : Type*} [Category* I] [Category* J] {S T : Sites J}

abbrev Coeffs.Arrow.rgOver {V : Sites I} {A : Coeffs S} {B : Coeffs V}
    (F : J ⥤ I) (u : A.Arrow (B.pre F)) :
    Cx.NatX A.Rsections (F.op ⋙ B.Rsections) :=
  u.rg

namespace Deep.Weave

open AlgebraicGeometry Arith.Local

variable {p : ℕ} [Fact p.Prime]
  {bc : GQp p → J ⥤ J}

abbrev Coef (S : Sites J) := ℕ → Coeffs S

abbrev Coef.Map (A : Coef S) (B : Coef T) := ∀ L, (A L).Arrow (B L)

structure CAction (bc : GQp p → J ⥤ J) (A : Coef S) where
  res {L K : ℕ} (h : (K : ℕ∞) ≤ L) (g : GQp p) :
    (A L).Arrow ((A K).pre (bc g))
  cup (L : ℕ) : (A L).Pairing (A L) (A L)

variable {A : Coef S} {B : Coef T}

structure CMaps (a : CAction bc A) (b : CAction bc B) (t : A.Map B) : Prop where
  res {L K : ℕ} (h : (K : ℕ∞) ≤ L) (g : GQp p) :
    ((t K).pre (bc g)).comp (a.res h g) = (b.res h g).comp (t L)
  cup (L : ℕ) : (a.cup L).MapsArrow (b.cup L) (t L) (t L) (t L)

abbrev Coef.rg (A : Coef S) : Series J :=
  fun L => (A L).Rsections

abbrev Coef.Map.rg (t : A.Map B) : A.rg.Map B.rg :=
  fun L => (t L).rg

abbrev CAction.rg (a : CAction bc A) : Actions bc A.rg where
  res h g := (a.res h g).rgOver (bc g)
  cup L := (a.cup L).rg

lemma CMaps.preserves {a : CAction bc A} {b : CAction bc B} {t : A.Map B}
    (ht : CMaps a b t) :
    Preserves a.rg b.rg t.rg where
  res h g := by
    have := congrArg Coeffs.Arrow.rg (ht.res h g)
    rw [Coeffs.Arrow.rg_comp, Coeffs.Arrow.rg_comp, Coeffs.Arrow.rg_pre] at this
    exact this
  cup L := (ht.cup L).rg

section

variable {U : Sites (SNC (Qpbar p))} {V : Sites (Sch p)}
    {A' : Coef U} {B' : Coef V}

abbrev Series.restrict (P : Series (Sch p)) : Series (SNC (Qpbar p)) :=
  fun L => Deligne.restrictBasis (P L)

abbrev Coef.restrict (P : Coef V) : Coef (V.pre (SnPair.openF _)) :=
  fun L => (P L).pre _

abbrev Coef.Map.rgRestrict (t : A'.Map B'.restrict) :
    A'.rg.Map B'.rg.restrict :=
  fun L => (t L).rgOver _

abbrev CAction.restrict (b : CAction schBC B') :
    CAction snBC B'.restrict where
  res h g := (b.res h g).pre _
  cup L := (b.cup L).whisker _

lemma CMaps.preserves_restrict {a : CAction snBC A'} {b : CAction schBC B'}
    {t : A'.Map B'.restrict} (ht : CMaps a b.restrict t) :
    Preserves a.rg b.rg.restrict t.rgRestrict :=
  ht.preserves
end
end Deep.Weave
end OAI.NumberTheory.Transcendence
