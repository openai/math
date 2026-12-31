module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bells.Peal
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Isobar

/-! # The comparison outcome -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Bells

open Langlands

open _root_.NumberField Langlands.GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]

def whereHT (ι : QpBar p ≃+* ℂ) (v : InfinitePlace F) : F →+* QpBar p :=
  ι.symm.toRingHom.comp ((archEmb v.Comp).comp (algebraMap F _))

variable [PeriodRings]

/-- A list of weight-zero geometric blocks with normalized isobaric partners;
we attach their probabilities directly. -/
structure Consort (F : Type) [Field F] [NumberField F]
    (ι : QpBar p ≃+* ℂ) (I : Type) [Fintype I] where
  X : I → FRep (QpBar p) (AbsGal F)
  geom i : (X i).Geometric
  dim i : 0 < (X i).dim
  weight i : (X i).HasWeight ι 0
  partner : I → Isobar F
  satake i : IsobarMatch ι (X i) 0 (partner i)
  x : I → ℝ
  nonneg i : 0 ≤ x i
  prob : ∑ i, x i = 1

namespace Consort

variable {I L : Type} [Fintype I] [Fintype L] {ι : QpBar p ≃+* ℂ}
  (s : Consort F ι I) (r : Consort F ι L) (v : InfinitePlace F)

def phi (i : I) := (s.partner i).params.infinite v

def cost : ℝ → ℝ := mean (s.phi v) (r.phi v) s.x r.x

def rate (i : I) : ℝ := s.x i / (s.X i).dim

def labels (i : I) := (s.X i).ht (whereHT ι v)

def Fits (lo : ℝ) (k : ℕ) : Prop :=
  ∀ i, ∀ a ∈ s.labels v i, lo ≤ a ∧ (a : ℝ) ≤ lo + k

def profile (a : ℤ) : ℝ := ∑ i, s.rate i * (s.labels v i).count a

def signature : ℝ := ∑ i, s.rate i *
  (ι ((s.X i).char (v.loc.galMap (AbsGal.archConj v.Comp)))).re

/-- Comparison at v and width k, giving both rates. -/
def Bound (k : ℕ) : Prop :=
  (∃ lo, s.Fits v lo k ∧ r.Fits v lo k) →
  (v.IsReal → s.signature v = r.signature v) →
  ∀ C : ℝ, (C = J k ∨ C = H k ∧ s.profile v = r.profile v) →
    Estimate (fun t => absDegree v.Comp / 2 * (G 0 t + C)) (s.cost r v)

def Regular : Prop := ∀ i j,
  let P := s.phi v i * (r.phi v j).dual
  P.Unitary ∧ 0 < P.dim


end Consort
end OAI.NumberTheory.Langlands.GaloisReciprocity.Bells
