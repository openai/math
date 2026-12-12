module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.CenteredTemplates
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.AuxiliaryStabilization
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.PermutationTrace

/-!
# Templates in Dome

Both places. Including quiet permutations and the D TemperatureCalibration.
Temperatures in step units.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice OAI.NumberTheory.Transcendence.Schanuel.CAT
open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

variable {ι : Type} [OperatorBounds] [Stabilize.{1,1}]
open Filter Topology

omit [OperatorBounds] [Stabilize.{1,1}] in
private lemma moved {X Y : Type} (e : X ≃ X) :
    Nat.card {p : X × Y // (e.prodCongr (.refl Y)) p ≠ p} =
      Nat.card {x : X // e x ≠ x} * Nat.card Y := by
  rw [← Nat.card_prod]
  refine Nat.card_congr ((Equiv.subtypeEquiv (.refl _) ?_).trans Equiv.prodSubtypeFstEquivSubtypeProd)
  intro p
  simp [Prod.ext_iff]

namespace AuxiliaryCompletion
variable {C : PriceSystem ι} {S : Mask (Safe C.mood)} {X Y : Safe C.mood}

lemma run_congr {g h : X ⇝ Y}
    (eq : ∀ (A : Safe C.mood) (x : Hall C (X ◇ A)), run (g ⨷ idG) x = run (h ⨷ idG) x)
    (y : AuxiliaryCompletion C S X) : run g y = run h y :=
  ((gallery C).inclusion S (lobby C)).run_congr eq y

lemma perm_small [NegligiblePermutation] (e : ∀ i, Equiv.Perm (X i))
    (h : Tendsto (fun i => (Nat.card {x // e i x ≠ x} : ℝ) / X.dim i) C.U (𝓝 0))
    (x : AuxiliaryCompletion C S X) : run (AdmissibleGate.perm e) x = x := by
  refine (run_congr (h := idG) ?_ x).trans (run_id _)

  intro Y y
  rw [par_id_id, run_id, AdmissibleGate.PermTrace.perm_idG, AdmissibleGate.PermTrace.perm_par]
  refine NegligiblePermutation.small C _ _ (h.congr fun i => ?_) y
  change _ = ((Nat.card {p : X i × Y i // ((e i).prodCongr (.refl (Y i))) p ≠ p}) : ℝ) /
    (X ◇ Y).dim i
  rw [moved, show (X ◇ Y).dim i = _ from Frame.dim_prod X.toFrame Y.toFrame i,
    Nat.cast_mul, Nat.card_eq_fintype_card (α := Y i)]
  exact (mul_div_mul_right _ _ (Y.dim_pos i).ne').symm
end AuxiliaryCompletion

namespace Dome

variable (C : PriceSystem ι) (S : Mask (Safe C.mood)) {X Y : Safe C.mood}

lemma perm_small [NegligiblePermutation] (e : ∀ i, Equiv.Perm (X i))
    (h : Tendsto (fun i => (Nat.card {x // e i x ≠ x} : ℝ) / X.dim i) C.U (𝓝 0))
    (x : Dome C S X) : run (AdmissibleGate.perm e) x = x :=
  CoreState.val_injective (AuxiliaryCompletion.perm_small e h x.val)

variable [Fact (FlagTests.FlagTemplateLaws C)]

def ghz (X : Safe C.mood) (b t : ℝ) : Dome C S X :=
  put S (Hall.tint C X b t)

def flag (X : Safe C.mood) (a : ∀ i, AddCommGroup (X i)) (b t : ℝ) : Dome C S X :=
  put S (Hall.banner C X a b t)

lemma val_ghz (X : Safe C.mood) (b t : ℝ) :
    (ghz C S X b t).val = AuxiliaryCompletion.put S (C.ghz X b t) := rfl

lemma val_flag (X : Safe C.mood) (a : ∀ i, AddCommGroup (X i)) (b t : ℝ) :
    (flag C S X a b t).val = AuxiliaryCompletion.put S (C.flag X a b t) := rfl

lemma ghz_zero (X : Safe C.mood) : ghz C S X 0 0 = o C S X :=
  CoreState.val_injective (congrArg (AuxiliaryCompletion.put S) (C.jarLeague.ghz_zero X))

lemma ghz_max (X : Safe C.mood) (b t : ℝ) :
    ghz C S X b (max b t) = ghz C S X b t :=
  CoreState.val_injective (congrArg (AuxiliaryCompletion.put S) (C.ghz_max ..))

lemma pack_ghz (hx : X.Warm) (hy : Y.Warm) (b t : ℝ) :
    ghz C S X b t ⊠ ghz C S Y b t = ghz C S (X ◇ Y) b t := by
  apply CoreState.val_injective
  rw [CoreState.val_pack, val_ghz, val_ghz, val_ghz,
    ← AuxiliaryCompletion.put_pack, C.jarLeague.pack_ghz hx hy]

lemma run_ghz (e : ∀ i, X i ≃ Y i) (hx : X.Warm) (b t : ℝ) :
    run (AdmissibleGate.perm e) (ghz C S X b t) = ghz C S Y b t := by
  apply CoreState.val_injective
  rw [CoreState.val_run, val_ghz, val_ghz, ← AuxiliaryCompletion.put_run, C.jarLeague.run_ghz e hx]

lemma dist_ghz_sq (hx : X.Warm) {b t b' t' : ℝ} (ht : b ≤ t) (ht' : b' ≤ t') :
    dist (ghz C S X b t) (ghz C S X b' t') ^ 2 =
      X.rate / 2 * ((b - b') ^ 2 + (t - t') ^ 2) := by
  rw [← CoreState.dist_val, val_ghz, val_ghz, AuxiliaryCompletion.dist_put, C.jarLeague.dist_ghz_sq hx ht ht']

lemma ghz_ctrl (e : ∀ i, (X i × Y i) ≃ (X i × Y i))
    (he : ∀ i p, (e i p).1 = p.1)
    (hx : X.Warm) (hy : Y.Warm)
    {a b c d : ℝ} (ha : a ≤ b) (hb : b ≤ c) (hc : c ≤ d) :
    run (AdmissibleGate.perm e) (ghz C S X a d ⊠ ghz C S Y b c) =
      ghz C S X a d ⊠ ghz C S Y b c := by
  apply CoreState.val_injective
  rw [CoreState.val_run, CoreState.val_pack, val_ghz, val_ghz,
    ← AuxiliaryCompletion.put_pack, ← AuxiliaryCompletion.put_run, C.jarLeague.ghz_ctrl e he hx hy ha hb hc]

variable [Digit] [NegligiblePermutation]

def skein (a : C.fire.Allows Digit.val) : TemperatureCalibration (Dome C S) where
  heat := ghz C S
  dist_heat hx _ _ _ ht ht' := by
    rw [dist_ghz_sq C S (hx.warm a) ht ht']
    ring
  run_heat hx e _ _ _ := run_ghz C S e (hx.warm a) _ _
  pack_heat hx hy _ _ _ := pack_ghz C S (hx.warm a) (hy.warm a) _ _
  ctrl_heat hx hy f _ _ _ hl ht :=
    ghz_ctrl C S (fun i => byKey (f i)) (fun _ _ => rfl)
      (hx.warm a) (hy.warm a) le_rfl hl ht
  perm_small e h x := perm_small C S e h x

lemma heat_eq (a : C.fire.Allows Digit.val) : (skein C S a).heat = ghz C S := rfl
end Dome

end OAI.NumberTheory.Transcendence.PeriodBounds
