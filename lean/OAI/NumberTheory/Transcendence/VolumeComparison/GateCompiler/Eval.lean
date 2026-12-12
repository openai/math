module

public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Syntax
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Assumptions
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.GHZ

/-!
# Evaluation in a hall of the OperatorBounds

Through-cloud evaluation of `Seed` and `Operand`. Uses the
`Program` interpretation (field-valued movements) for primitive
gates. Templates are in FlagTests conventions including truncation of
nonnegative templates; temperatures are limits through the cloud
(and are in units of the placement step).
Results are the actual points, without a recentering.
This is totalized; as in the ingredient APIs, admissibility of
the data, valid ranges, gate budgets, etc. are separate questions.

References and credits as in `Syntax`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison
open OAI.NumberTheory.Transcendence.Schanuel CAT Presentation Circuit PeriodBounds Filter

variable [OperatorBounds] {ι : Type} {G : Reg ι → Type*} {F : Reg ι → Type*}
    {G' : Reg ι → Type*} {F' : Reg ι → Type*}

/-- Evaluation of a seed prescription. -/
def Seed.eval (C : PriceSystem ι) (σ : Program C.mood G) :
    {X : Reg ι} → Seed G X → Hall C (X.safe C.mood)
  | _, .O _ => hallO C _
  | _, .ghz _ b t => C.ghz _ (limUnder C.U b) (limUnder C.U t)
  | _, .flag _ a b t => C.flag _ a (limUnder C.U b) (limUnder C.U t)
  | _, .seg u x y => chord (x.eval C σ) (y.eval C σ) (limUnder C.U u)
  | _, .tensor x y => x.eval C σ ⊠ y.eval C σ
  | _, .perm e x => run (AdmissibleGate.perm e) (x.eval C σ)
  | _, .gate s x => (s.eval σ).act C (x.eval C σ)

/-- Evaluation of an operand, using two (potentially independent)
interpretations of gates for the seed and final parts. -/
def Operand.eval (C : PriceSystem ι) (σ : Program C.mood G) (τ : Program C.mood F)
    {X : Reg ι} (x : Operand G F X) : Hall C (X.safe C.mood) :=
  (x.finalGate.eval τ).act C (x.seed.eval C σ)

/-- Budget predicate on primitive gates: moves the origin in a strip of width B. -/
def Earnings (C : PriceSystem ι) (σ : Program C.mood G) (B : ℝ) (X : Reg ι) (g : G X) : Prop :=
  ShiftedLattice.Strip (hallO C _) ((σ X g).act C (hallO C _)) B

variable {C : PriceSystem ι} {X : Reg ι}

lemma Earnings.mono {σ : Program C.mood G} {g : G X} {B B' : ℝ}
    (h : Earnings C σ B X g) (hB : B ≤ B') :
    Earnings C σ B' X g := ShiftedLattice.Strip.mono h hB

lemma Seed.eval_map (f : ∀ X, G X → G' X) (σ : Program C.mood G') (x : Seed G X) :
    (x.map f).eval C σ = x.eval C (fun X g => σ X (f X g)) := by
  induction x <;> simp only [map, eval, Script.eval_map, *]

lemma Operand.eval_map (f : ∀ X, G X → G' X) (g : ∀ X, F X → F' X)
    (σ : Program C.mood G') (τ : Program C.mood F') (x : Operand G F X) :
    (x.map f g).eval C σ τ =
      x.eval C (fun X a => σ X (f X a)) (fun X a => τ X (g X a)) := by
  simp only [eval, seed_map, finalGate_map, Script.eval_map, Seed.eval_map]

variable {σ σ' : Program C.mood G} {τ τ' : Program C.mood F}

lemma Seed.eval_congr {x : Seed G X} (h : x.All (fun X g => σ X g = σ' X g)) :
    x.eval C σ = x.eval C σ' := by
  induction x with
  | O | ghz | flag => rfl
  | seg _ _ _ i j | tensor _ _ i j => rw [eval, eval, i h.1, j h.2]
  | perm _ _ i => rw [eval, eval, i h]
  | gate _ _ i => rw [eval, eval, Script.eval_congr h.1, i h.2]

lemma Operand.eval_congr {x : Operand G F X}
    (h : x.All (fun X g => σ X g = σ' X g) (fun X g => τ X g = τ' X g)) :
    x.eval C σ τ = x.eval C σ' τ' := by
  rw [eval, eval, Seed.eval_congr h.1, Script.eval_congr h.2]

namespace Seed

omit [OperatorBounds] in
private lemma lim_temper {B : ℝ} {ℓ : Filter ι} {t : ι → ℝ}
    (h : ∀ᶠ i in ℓ, |t i| ≤ B) :
    limUnder ℓ (temper B t) = limUnder ℓ t :=
  congrArg Filter.lim (map_congr (h.mono fun _ hi => ite_eq_left hi))

lemma Tepid.eval_clamp {L : ℕ} {B : ℝ} {x : Seed G X}
    (h : x.Tepid C.U L B) :
    (x.clamp B).eval C σ = x.eval C σ := by
  induction x with
  | O => rfl
  | ghz | flag => rw [Seed.clamp, eval, eval, lim_temper h.2.1, lim_temper h.2.2]
  | seg _ _ _ i j | tensor _ _ i j => rw [Seed.clamp, eval, eval, i h.1, j h.2]
  | perm _ _ i | gate _ _ i => rw [Seed.clamp, eval, eval, i h]

end Seed

end OAI.NumberTheory.Transcendence.VolumeComparison
