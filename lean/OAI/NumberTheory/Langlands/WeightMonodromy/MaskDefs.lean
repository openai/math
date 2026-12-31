module

public import OAI.NumberTheory.Langlands.FRep.TraceDefs
public import OAI.NumberTheory.Langlands.TraceSpectra
public import OAI.NumberTheory.Langlands.ClosureHom.Open
public import OAI.NumberTheory.Langlands.FRep.Res
public import OAI.NumberTheory.Langlands.WeilHeight
public import OAI.NumberTheory.Langlands.PNT.Ideals

/-!
# Z:mask — recognition after multiplying by regular character
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open _root_.Filter Topology

namespace Mask

variable {p : ℕ} [Fact p.Prime] (X : FRep (QpBar p) (AbsGal ℚ))
  (ι : AlgClosure ℚ →+* QpBar p)

open Classical in
def FullMass (S : Set (FinPlace ℚ)) : Prop :=
  Tendsto (fun T : ℝ => (PNT.ideals ℚ).mass
    (fun v => if v ∉ S then (1 : ℝ) else 0) (Set.Icc T (2*T)) / T) atTop (𝓝 0)

/-- Arithmetic hypotheses. Completely split encoded by (chosen) arithmetic Frobenius
in the range, as usual off the ramification set. -/
structure Split {K : Type} [Field K] (f : ClosureHom ℚ K) : Prop where
  normal : f.range.Normal
  height : ∃ (E : IntermediateField ℚ (AlgClosure ℚ)), FiniteDimensional ℚ E ∧
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ v : FinPlace ℚ in cofinite, v.aFrob ∈ f.range →
      (∃ x ∈ E, X.aFrobTrace v = ι x) ∧
      weilHeight (X.aFrobTrace v) ≤ C * (1 + Real.log v.q) ^ C
  denom : ∃ (m : ℕ), 0 < m ∧ ∃ S, FullMass S ∧
    ∀ v ∈ S, v.aFrob ∈ f.range → IsIntegral ℤ (m * X.aFrobTrace v)

def Conclusion : Prop :=
  ∃ E : IntermediateField ℚ (AlgClosure ℚ), FiniteDimensional ℚ E ∧
  ∀ {F : Type} [Field F] [NumberField F] (f : ClosureHom ℚ F),
    ∃ S ∈ (cofinite : Filter (FinPlace F)),
    ∀ Y : FRep (QpBar p) (AbsGal F), Y.Simple → Y.IsSubquotient (X.galRes f) →
      ∃ w : ℕ, ∀ v ∈ S, RootsOver ι E (Y.aFrobRoots v) ∧
        ∀ x ∈ Y.aFrobRoots v,
          IsIntegral ℤ x ∧ HasAllNorm x ((v.q : ℝ) ^ ((w : ℝ) / 2))

end Mask

/-- Stronger: no rational lattice, no algebraicity of eigenvalues, final field
common to all extensions. -/
def MaskTheorem : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {X : FRep (QpBar p) (AbsGal ℚ)}
  {ι : AlgClosure ℚ →+* QpBar p} {K : Type} [Field K] [NumberField K]
  {f : ClosureHom ℚ K}, X.IsContinuous → X.FinitelyRamified → Mask.Split X ι f →
    Mask.Conclusion X ι

end OAI.NumberTheory.Langlands.WeightMonodromy
