module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.DigitCalibration
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplateLaws

/-!
# Centered Hall templates

In both cases (archimedean and p), temperature in step units.
`tint` and `banner` are CoreState wrappers for FlagTests `ghz` and
`flag`. Plus the D reading hypotheses for CoreState.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit Filter Topology

/-- Permutations of vanishing support fraction act trivially
(variant of the earlier quiet-permutation argument). -/
class NegligiblePermutation : Prop where
  small {ι : Type} [OperatorBounds] (C : PriceSystem ι) (X : Safe C.mood)
    (e : ∀ i, Equiv.Perm (X i))
    (h : Tendsto (fun i => (Nat.card {x // e i x ≠ x} : ℝ) / X.dim i) C.U (𝓝 0))
    (x : Hall C X) : run (AdmissibleGate.perm e) x = x

variable {ι : Type} [OperatorBounds] (C : PriceSystem ι) [Fact (FlagTests.FlagTemplateLaws C)]

lemma PriceSystem.jarLeague : FlagTests.FlagTemplateLaws C := Fact.out

namespace Hall

def tint (X : Safe C.mood) (b t : ℝ) : CoreState (Hall C) X :=
  ⟨C.ghz X b t, C.jarLeague.balanced_ghz X b t⟩

def banner (X : Safe C.mood) (a : ∀ i, AddCommGroup (X i)) (b t : ℝ) :
    CoreState (Hall C) X :=
  ⟨C.flag X a b t, C.jarLeague.balanced_flag X a b t⟩

@[simp] lemma val_tint (X : Safe C.mood) (b t : ℝ) : (tint C X b t).val = C.ghz X b t := rfl

@[simp] lemma val_banner (X : Safe C.mood) (a : ∀ i, AddCommGroup (X i)) (b t : ℝ) :
    (banner C X a b t).val = C.flag X a b t := rfl

variable [Digit] [NegligiblePermutation]

def skein (a : C.fire.Allows Digit.val) : TemperatureCalibration (CoreState (Hall C)) where
  heat := tint C
  dist_heat hx _ _ _ ht ht' := by
    rw [← CoreState.dist_val, val_tint, val_tint, C.jarLeague.dist_ghz_sq (hx.warm a) ht ht']
    ring
  run_heat hx e _ _ _ :=
    CoreState.val_injective (C.jarLeague.run_ghz e (hx.warm a) _ _)
  pack_heat hx hy _ _ _ :=
    CoreState.val_injective (C.jarLeague.pack_ghz (hx.warm a) (hy.warm a) _ _)
  ctrl_heat hx hy f _ _ _ hl ht :=
    CoreState.val_injective (C.jarLeague.ghz_ctrl (fun i => byKey (f i))
      (fun _ _ => rfl) (hx.warm a) (hy.warm a) le_rfl hl ht)
  perm_small e h x :=
    CoreState.val_injective (NegligiblePermutation.small C _ e h x.val)

lemma heat_eq (a : C.fire.Allows Digit.val) : (skein C a).heat = tint C := rfl

end Hall

end OAI.NumberTheory.Transcendence.PeriodBounds
