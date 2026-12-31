module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cold
public import OAI.NumberTheory.Langlands.LatticeModifications.Tier
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Detect
public import OAI.CategoryTheory.Langlands.TailTensor

/-!
# Negative pricing criterion for seeds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open FieldSetup Scope Scope.Quake _root_.Topology Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}

namespace SeedPatch

variable {q : l.Quake} {s : Bool} (X Y : SeedPatch q s)

/-- Site marked by offset at the root. -/
def mark (g : Offset S.n F) : q.Site s := ⟨X.root.center.string s, X.root.addr g⟩

/-- No nearby identification of labels with same degree and reduction. -/
def Apart (V : Set (Offset S.n F)) : Prop :=
  ∀ g ∈ X.mask, ∀ h ∈ Y.mask, ∀ w : l.Window, w.1 ∈ V →
    ((X.mark g).window w).Common (Y.mark h) →
    ¬ SameReduction ((X.mark g).window w).string (Y.mark h).string

def Clings (u : ℝ) (v : S.clock.Osc → ℝ) (d : ℝ) : Prop :=
  ∀ y ∈ X.root.shell (u • v),
    Tags.String.Box (Fr.ideal p) (fun _ ↦ d) (X.root.center.string s) (y.string s)

/-- We need the tier bound on the active side only. -/
structure Sheltered (n r : ℕ) (Ω : Set (Offset S.n F)) : Prop where
  tier : (X.root.center.string s).Bounded n
  level (g) : g ∈ X.mask → X.root.addr g ∈ S.levels r
  span (g h) : g ∈ X.mask → h ∈ X.mask → g⁻¹ * h ∈ Ω

end SeedPatch

def Micro.coldBank (m : Micro) (k : Fin m.trunc) (multi : Bool) : Finset m.Leaf :=
  if multi then {some (k, true), some (k, false)} else {some (k, true)}

namespace Rates

open CategoryTheory.Langlands

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}

abbrev VoxPredicate (R : RateAtlas K) (p : Nat.Primes) :=
  ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C], Vox R p C → Prop

def Icy (has : VoxPredicate R p) (l : S.Scope p) (n : ℕ) (B : ℝ)
    (hood : ℕ → Set (Offset S.n F)) : Prop :=
  ∀ (a : S.QuakeShape) (s : Bool) (U : Set S.clock.Color), IsCompact U →
    (∀ t ∈ U, Ordered p a s t) →
    ∀ (x : Chip) (k N : ℕ) (g : ℝ), 0 < g →
    ∃ j > (0 : ℝ), ∀ c ∈ Set.Ioo 0 j,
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

def Icing (has : VoxPredicate R p) (l : S.Scope p) : Prop :=
  ∀ n B, ∃ hood, (∀ r, hood r ∈ 𝓝 1) ∧ Icy has l n B hood

end Rates

end OAI.NumberTheory.Langlands.LatticeModifications
