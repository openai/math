module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Paint
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Adele
import OAI.NumberTheory.Langlands.Fr.Span
import OAI.NumberTheory.Langlands.Fr.Height
import OAI.NumberTheory.Langlands.Fr.Valuation

/-!
# Changing the rational coordinates before presenting a sheet

We use this to charge for the effect of a transvection based
on a special rational matrix: move the source row first.
Through given bounds we can still use the same calibration
depth and thickness budget, without changing the actual row
represented.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hive.Shift

open Matrix Period Digit Rates

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

variable (d : GL ι ℚ)

private theorem almost_everywhere :
    ∀ᶠ q in Filter.cofinite, ∀ [Fact q.Prime], lat (castQ ℚ_[q] d) = lat 1 := by
  let a := GeneralLinearGroup.map (algebraMap ℚ (Adele ℚ)) d
  filter_upwards [(fromAdele a).restricted] with q h
  intro _
  have : (fromAdele a).fin q = castQ ℚ_[q] d := by
    ext i j
    change Adele.padic q (algebraMap ℚ _ (d i j)) = algebraMap ℚ _ (d i j)
    simp
  rw [← this]
  exact h

def setup (Λ : Period ι) : Period ι where
  real := Λ.real * (castQ ℝ d)⁻¹
  fin q _ := castQ ℚ_[q] d * Λ.fin q
  restricted := by
    filter_upwards [almost_everywhere d, Λ.restricted] with q hd h
    intro _
    rw [lat_mul_eq_mul.mpr h, mul_one]
    exact hd

private theorem gauge (Λ : Period ι) :
    Λ.Gauge (setup d Λ) p d := ⟨fun _ _ _ ↦ rfl, by simp [Period.trans, setup]⟩

variable (T : Traj p ι)

def turn : Traj p ι where
  Λ := setup d T.Λ
  M u := Fr.rat (castQ _ d) * T.M u

private theorem turn_warp (D : ℝ) : T.Warp (turn d T) d D :=
  ⟨(gauge d T.Λ).1, Fr.SubTo.refl _, Fr.SubTo.refl _⟩

attribute [local instance] Fr.degreeAPI

private theorem height_sign (g : GL ι ℚ_[p.val]) :
    Fr.height (fun _ ↦ Fr.rat g) = -ld g := by
  rw [Fr.height_const, Fr.deg_rat, ld, Padic.norm_eq_zpow_neg_valuation g.det.ne_zero,
    Real.log_zpow]
  push_cast
  rw [neg_mul, neg_neg]
  rfl

theorem sane_turn (h : T.Sane) : (turn d T).Sane where
  step := h.step.map (Fr.rat (castQ _ d) * ·)
  mean := by
    show Fr.height _ + (setup d T.Λ).offVol p.val = 0
    rw [(gauge d T.Λ).offVol]
    change Fr.height (fun u ↦ _ * T.M u) + _ = 0
    rw [Fr.height_mul (StepOn.const _) h.step, height_sign]
    have e : Fr.height T.M + T.Λ.offVol p.val = 0 := h.mean
    linear_combination e

def leaf (g b : GL ι ℚ_[p.val]) (D : ℝ) : Sheet p ι where
  T := T
  g := g
  b := b
  col u := Fr.span (D * Real.exp (-u)) (T.M u) ⊓ (Fr.cols (Fr.rat g).val).range

variable {T} {s D : ℝ} {g b : GL ι ℚ_[p.val]}

private theorem prepared
    {T' : Traj p ι} (see : T'.See T 1 D)
    (h : T.Sane) (bounds : Fr.Bounds g b T.M D)
    (gth : (T.Λ.atP g).Thick (body s)) (bth : (T.Λ.atP b).Thick (body s)) :
    (leaf T g b D).Valid s D T' where
  sane := h
  see := see
  bounds := bounds
  thick_g := gth
  thick_b := bth
  col_le _ _ := inf_le_right
  lift u hu := by
    change Fr.span _ (T.M u) ⊓ _ ⊔ _ = _
    rw [inf_sup_assoc_of_le _ Fr.deep_le_span]
    exact inf_eq_left.mpr (bounds.upper u hu).span

theorem valid_leaf
    (h : T.Sane) (bounds : Fr.Bounds g b T.M D)
    (gth : (T.Λ.atP g).Thick (body s)) (bth : (T.Λ.atP b).Thick (body s)) :
    (leaf T g b D).Valid s D T :=
  prepared (Traj.See.refl _ _) h bounds gth bth

theorem valid_turn
    (h : T.Sane) (bounds : Fr.Bounds g b T.M D)
    (gth : (T.Λ.atP g).Thick (body s)) (bth : (T.Λ.atP b).Thick (body s)) :
    (leaf (turn d T) (castQ _ d * g) (castQ _ d * b) D).Valid s D T := by
  have hs := sane_turn d T h
  have hw := turn_warp d T D
  have hg := gauge (p := p) d T.Λ
  have keep (a : GL ι ℚ_[p.val]) :
      ((turn d T).Λ.atP (castQ _ d * a)).Thick (body s) ↔
      (T.Λ.atP a).Thick (body s) := by
    unfold turn Thick
    rw [hg.ml (g := a) rfl]
  exact prepared ⟨d, hw, hg.2⟩ hs (hw.bounds hs.step bounds)
    ((keep _).mpr gth) ((keep _).mpr bth)

end OAI.NumberTheory.Langlands.LatticeModifications.Hive.Shift
