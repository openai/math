module

public import OAI.NumberTheory.Langlands.LatticeModifications.Icing

/-!
# A refinement for local rank

We also need to track the proportional small-order interval.
Splitting this few-line variant of the Weather corollary out
to avoid changes in high fan-in modules.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands

open FieldSetup Scope _root_.Topology Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes}
  [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}

def IcingBand (has : VoxPredicate R p) (l : S.Scope p) : Prop :=
  ∀ n B, ∃ hood : ℕ → Set (Offset S.n F), (∀ r, hood r ∈ 𝓝 1) ∧
  ∀ (a : S.QuakeShape) (s : Bool) (U : Set S.clock.Color), IsCompact U →
    (∀ t ∈ U, Ordered p a s t) →
    ∀ (k N : ℕ) (g : ℝ), 0 < g →
    ∃ j > (0 : ℝ), ∀ x : Chip, ∀ c ∈ Set.Ioo 0 (j * x.width),
      ∀ r, ∀ V ∈ 𝓝 (1 : Offset S.n F),
      ∀ᶠ m in comap Micro.M atTop,
        ∀ {q : l.Quake}, q.shape = a →
          ∀ (hk : k < m.trunc), ∀ t ∈ U, ‖t‖ ≤ B →
          ∀ (u : ℝ), 0 < u → ∀ v,
          ∀ {τ : Type} [Fintype τ] (P : τ → SeedPatch q s),
            Fintype.card τ ≤ N →
            (∀ i, (P i).Sheltered n r (hood r)) →
            (∀ i, (P i).Clings u v (u * g)) →
            Pairwise (fun i j ↦ (P i).Apart (P j) V) →
            ∀ multi, (multi = true ∨ Subsingleton τ) →
            ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
              [LocalCore C] [SemTensor C] [TailTensor C],
              ∀ D : Vox R p C, has D →
                D.Cold x m (m.coldBank ⟨k, hk⟩ multi) P t u v (u * c)

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
