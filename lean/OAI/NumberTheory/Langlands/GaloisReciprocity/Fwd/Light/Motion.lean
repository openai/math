module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Light.Focus
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Feed
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.MatrixTape.HasMatrix
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocPlaced.Placed
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Transfer
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocCompatible.Compatible
import OAI.NumberTheory.Langlands.Param.FactorTwist
import OAI.NumberTheory.Langlands.UnitaryCore
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.FinPlace.Residue

/-! Retaining a tape character through transfer. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Light

open FRep _root_.Filter GlobalLanglandsGroup WeilDegree
open scoped Topology ComplexConjugate

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {ℓ : ℕ} [Fact ℓ.Prime]
  {ι : QpBar ℓ ≃+* ℂ} {a : ℤ} {X : FRep (QpBar ℓ) (AbsGal ℚ)}

variable {L : Type} [Group L] [TopologicalSpace L] [GalCompact L] [HasLoc L]
  {e' : ClosureHom ℚ ℚ}

local notation "i₀" => ClosureHom.id ℚ

/-- All finite localizations are still read off from the matrix coefficient. -/
@[expose] def Remembers (t : MatrixTape K) (a : ℤ) (n : ℕ)
    (P : Param (ZF L e')) : Prop :=
  ∀ v : FinPlace ℚ, ∀ wu, pitchWeight a v ^ deg wu.1 * P.char (locFin L e' v wu) =
    n * t.coeff (ZF.subtype K i₀ (locFin K i₀ v wu))

variable [Stabilizers K] [LocPlaced K] [LocCompatible K]
  {t : MatrixTape K} {s : Signal}
  {D : Set (FinPlace ℚ)}

theorem plays_conj {v : FinPlace ℚ} (h : t.Plays s v) (a : ZF K i₀) (wu) :
    t.coeff (ZF.subtype K i₀ (a * locFin K i₀ v wu * a⁻¹)) = s.rho v.p (deg wu.1) := by
  let e := i₀
  let r := ZF.subtype K e
  obtain ⟨x, hx, hs⟩ := LocPlaced.fin (K := K) e v
  let g := locFin K e v wu
  apply h (r a • x) ((x.place_smul e a).trans hx)
  · change r (a * g * a⁻¹) • _ = _
    have : r g • x = x := hs wu
    rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, inv_smul_smul, this]
  · change (a.1 * (locFin K e v wu).fst * a.1⁻¹).toAdd = _
    rw [mul_comm a.1, mul_inv_cancel_right]
    rw [LocCompatible.time_fin, LocalWeil.ntime_apply_na, ← LocalWeil.deg_eq]
    rw [v.resCard_comp, v.q_rat, logPrime]

theorem play_loc {v : FinPlace ℚ} (hf : Feeds ι a X D s)
    (hv : v.p ∈ s.good) (h : t.Plays s v) (wu) :
    X.dim * t.coeff (ZF.subtype K i₀ (locFin K i₀ v wu)) =
      note ι a X v (deg wu.1) := by
  have e := plays_conj h 1 wu
  rw [one_mul, inv_one, mul_one] at e
  rw [e, hf.powers v hv]

lemma Remembers.local_power {P : Param (ZF L e')} (r : Remembers t a X.dim P)
    {v : FinPlace ℚ} (hf : Feeds ι a X D s)
    (hv : v.p ∈ s.good) (h : t.Plays s v) (wu) :
    P.char (locFin L e' v wu) = ι (X.char (v.aFrob ^ deg wu.1)) := by
  have e := (r v wu).trans (play_loc hf hv h wu)
  exact mul_left_cancel₀ (zpow_ne_zero _ (pitchWeight_ne a v)) e

open PNT

theorem supply_motion [Transfer K L] [LocSM1 K] [LocSmoothSM1 K]
    [PeriodRings] [GeoAPI] [IdealTheorem] [FrobeniusDensity] [ClearPNT] [LAG.SimpleEigenAPI]
    (solo : Solo X) (c : Clear ι a X)
    (hf : Feeds ι a X D s)
    (h : ∀ᶠ v in cofinite, v.p ∈ s.good ∧ t.Plays s v) :
    ∃ P : Param (ZF L e'), P.Simple ∧ Remembers t a X.dim P := by
  let r := ZF.subtype K i₀
  have get : ∃ d : UDual (ZF K i₀), ∀ z,
      X.dim * t.coeff (r z) = d.char z := by
    refine recognize (t.γ.comp r.toMonoidHom) (fun x => (t.cont x).comp r.continuous)
      t.o solo c ?_ ?_
    · filter_upwards [h]
      rintro v ⟨_, hp⟩
      exact ⟨_, fun g => plays_conj hp g _⟩
    · filter_upwards [h]
      rintro v ⟨hv, hp⟩ k
      change X.dim * t.coeff (ZF.subtype K i₀ (aFrob K i₀ v ^ k)) = _
      rw [aFrob, ← map_pow, play_loc hf hv hp]
      simp
  obtain ⟨d, hd⟩ := get
  let Q := d.toParam.twist ((a : ℂ) / 2)
  obtain ⟨P, hp, -, -, hs, _⟩ := Transfer.extend (K' := L) e' Q
  refine ⟨P, hs.mpr ((Param.simple_twist ..).mpr d.simple_toParam), ?_⟩

  intro v wu
  let z := locFin K i₀ v wu
  let j := deg wu.1
  have boost : Complex.exp ((a : ℂ) / 2 * HasTime.time z) = (timbre a v : ℂ) ^ j := by
    have e : HasTime.time z = j * Real.log v.q := by
      change (locFin K i₀ v wu).fst.toAdd = _
      rw [LocCompatible.time_fin, LocalWeil.ntime_apply_na, ← LocalWeil.deg_eq, v.resCard_comp]
    rw [e, timbre_exp]
    push_cast
    rw [← Complex.exp_int_mul]
    ring_nf
  change pitchWeight a v ^ j * (P.locFin v).char wu = X.dim * t.coeff (r z)
  rw [hd, hp]
  change pitchWeight a v ^ j * Q.char z = d.char z
  rw [Param.char_twist, d.char_toParam, boost, pitchWeight, inv_zpow,
    inv_mul_cancel_left₀ (zpow_ne_zero _ (by exact_mod_cast (timbre_pos a v).ne'))]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Light
