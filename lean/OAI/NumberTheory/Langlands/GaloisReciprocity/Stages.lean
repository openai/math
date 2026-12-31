module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Weak
public import OAI.NumberTheory.Langlands.CoreArch
public import OAI.NumberTheory.Langlands.Param.Weight
public import OAI.NumberTheory.Langlands.GaloisReciprocity.WeilTrace
public import OAI.NumberTheory.Langlands.FRep.HT
public import OAI.NumberTheory.Langlands.ArchGalois

/-!
# Stages of reciprocity

Main interfaces (after Weak, before WD match).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open Langlands
open Langlands.GlobalLanglandsGroup _root_.NumberField

variable [PeriodRings] {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]

variable (K)

/-- The inverse-zero construction supplies the backward correspondence
for unitary, L-algebraic parameters over ℚ. -/
class BackwardZero : Prop where
  autImage : ∀ {e : ClosureHom ℚ ℚ} {p : ℕ} [Fact p.Prime]
    (ι : QpBar p ≃+* ℂ) {P : Param (ZF K e)}, P.LAlg → P.Unitary → AutImage ι P

/-- Every L-algebraic parameter has a geometric realization. -/
class Backward : Prop where
  autImage : ∀ {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
    {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ)
    {P : Param (ZF K e)}, P.LAlg → AutImage ι P

/-- Intermediate stage: at imaginary quadratic fields splitting the coefficient
prime, we have comparison at a second split prime. -/
class SplitTrace : Prop where
  spec : ∀ {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
    {X : FRep (QpBar p) (AbsGal F)} {v : FinPlace F},
    ImagSplit F p → X.Simple → X.Geometric → X.HasWeight ι 0 →
    ImagSplit F v.p.val → v.p.val ≠ p →
    WeilTrace ι X (aut K e ι X) v


/-- Away from the coefficient prime, comparison on all Weil elements
of negative degree. -/
class AwayTrace : Prop where
  spec : ∀ {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ)
    {X : FRep (QpBar p) (AbsGal F)} {v : FinPlace F},
    X.Geometric → v.p.val ≠ p →
    WeilTrace ι X (aut K e ι X) v

variable {K} {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F} {p : ℕ} [Fact p.Prime]

/-- Infinity comparison of oriented weights (incl multiplicities). -/
def Angles (ι : QpBar p ≃+* ℂ) (X : FRep (QpBar p) (AbsGal F)) (P : Param (ZF K e)) (w : ℤ) : Prop :=
  ∀ τ : F →+* QpBar p, P.archWeights (ι.toRingHom.comp τ) =
    (X.ht τ).map (fun a => (w+2*a, -(w:ℂ)/2))

/-- Real-place comparison of signs. -/
def Signs (ι : QpBar p ≃+* ℂ) (X : FRep (QpBar p) (AbsGal F)) (P : Param (ZF K e)) (w : ℤ) : Prop :=
  ∀ v : InfinitePlace F, v.IsReal →
    ι (X.char (v.loc.galMap (AbsGal.archConj v.Comp))) = Complex.I ^ w * P.jTrace v

variable {ι : QpBar p ≃+* ℂ} {X : FRep (QpBar p) (AbsGal F)} {P : Param (ZF K e)} {w : ℤ}

lemma Angles.at_embedding (h : Angles ι X P w) (σ : F →+* ℂ) :
    P.archWeights σ =
      (X.ht (ι.symm.toRingHom.comp σ)).map (fun a => (w+2*a, -(w:ℂ)/2)) := by
  rw [← h]
  congr 1
  ext; simp


lemma Angles.lAlg (h : Angles ι X P w) : P.LAlg := by
  intro σ b hb
  rw [h.at_embedding] at hb
  obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hb
  exact (lIntegral_iff _).mpr
    ⟨a,-w-a,by dsimp; ring,by dsimp; push_cast; ring⟩

lemma Angles.hasRadial (h : Angles ι X P w) : P.HasRadial w := by
  intro σ b hb
  rw [h.at_embedding] at hb
  obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hb
  rfl

variable (K)

/-- Archimedean comparison. -/
class ArchMatch : Prop where
  spec : ∀ {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
    {X : FRep (QpBar p) (AbsGal F)} {w : ℤ},
    X.Geometric → X.HasWeight ι w →
    Angles ι X (aut K e ι X) w ∧ Signs ι X (aut K e ι X) w

lemma ArchMatch.angles [ArchMatch K] (e : ClosureHom ℚ F)
    (h : X.Geometric) (hw : X.HasWeight ι w) :
    Angles ι X (aut K e ι X) w :=
  (ArchMatch.spec e h hw).1

lemma ArchMatch.signs [ArchMatch K] (e : ClosureHom ℚ F)
    (h : X.Geometric) (hw : X.HasWeight ι w) :
    Signs ι X (aut K e ι X) w :=
  (ArchMatch.spec e h hw).2

end OAI.NumberTheory.Langlands.GaloisReciprocity
