module

public import OAI.NumberTheory.Langlands.LatticeModifications.Icing

/-!
# Uniform separation for seeds on readable patches
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open FieldSetup Scope Scope.Quake _root_.Topology Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}

def FieldSetup.Scope.Reads (l : S.Scope p) (K : Subgroup l.J) (x : l.geometry.Foot) : Prop :=
  letI := l.action
  x.Reads K

namespace SeedPatch

variable {q : l.Quake} {s : Bool}

def footing (X : SeedPatch q s) : l.geometry.Foot :=
  ⟨X.root.center.label, X.mask⟩

/-- No nearly vertical identification of labels with same degree and reduction,
other than shifting along a patch. -/
def Distinct {τ : Type} (P : τ → SeedPatch q s) (V : Set (Offset S.n F)) : Prop :=
  ∀ i, ∀ g ∈ (P i).mask, ∀ j, ∀ h ∈ (P j).mask,
    ∀ w : l.Window, w.1 ∈ V →
      (((P i).mark g).window w).Common ((P j).mark h) →
      SameReduction (((P i).mark g).window w).string ((P j).mark h).string →
      i = j ∧ g * w.1 = h

end SeedPatch

namespace Rates

open CategoryTheory.Langlands

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}

def IcingPlus (has : VoxPredicate R p) (l : S.Scope p) : Prop :=
  ∀ (a : S.QuakeShape) (s : Bool) (U : Set S.clock.Color), IsCompact U →
    (∀ t ∈ U, Ordered p a s t) →
    ∀ (n k : ℕ) (J : Subgroup l.J), IsCompact (J : Set l.J) → IsOpen (J : Set l.J) →
    ∃ j > (0 : ℝ), ∀ (x : Chip) (g : ℝ), 0 < g →
      ∀ (N : ℕ) (c : ℝ), 0 < c → c * N ≤ j * g * x.width → 0 < N →
      ∀ V ∈ 𝓝 (1 : Offset S.n F),
      ∀ T : Finset l.geometry.Foot,
      ∀ᶠ m in comap Micro.M atTop,
        ∀ {q : l.Quake}, q.shape = a →
          ∀ (hk : k < m.trunc), ∀ t ∈ U, ∀ (u : ℝ), 0 < u → ∀ v,
          ∀ {τ : Type} [Fintype τ] (P : τ → SeedPatch q s),
            Fintype.card τ ≤ N →
            (∀ i, (P i).footing ∈ T) →
            (∀ i, l.Reads J (P i).footing) →
            (∀ i, ((P i).root.center.string s).Bounded n) →
            (∀ i, (P i).Clings u v (u * g)) →
            SeedPatch.Distinct P V →
            ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
              [LocalCore C] [SemTensor C] [TailTensor C],
              ∀ D : Vox R p C, has D →
                D.Cold x m (m.coldBank ⟨k, hk⟩ true) P t u v (u * c)

end Rates

end OAI.NumberTheory.Langlands.LatticeModifications
