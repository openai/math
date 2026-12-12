module

public import OAI.NumberTheory.Transcendence.Geo.Spread.CellExamples
public import OAI.NumberTheory.Transcendence.Geo.Limit.Formal
public import OAI.NumberTheory.Transcendence.Geo.Along.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import OAI.NumberTheory.Transcendence.Shared.PadicSpread

/-!
# Spread-out models over ℤ[1/n!] and ℤp
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Spread

open Filter CategoryTheory AlgebraicGeometry

section

universe u

/-- A finitely presented scheme descends to sufficiently late stages. -/
theorem sft_descends {I : Type u} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    [BasicFacts.{u}] (S : Tower (WithTop I)) [S.Good]
    (X : SFT (S.obj ⊤)) (fp : IsFP X.π)
    (P : MorphismProperty Scheme.{u}) [Spreads P] (h : P X.π) :
    ∀ᶠ c : I in atTop, ∃ Y : SFT (S.obj ↑c),
      P Y.π ∧ Nonempty (X ≅ Y.baseChange (S.map le_top)) := by
  obtain ⟨d, x, ⟨U⟩⟩ := (spread_obj S X fp).exists
  refine From.start d ((U.spread P h).from_scope.mono ?_)
  intro c hdc hc
  exact ⟨x.val ((⊥ : Scope c).up hdc), hc ⊥,
    ⟨U.iso (le_top (a := (⊥ : Scope c).up hdc))⟩⟩

end

/-- The ring ℤ[1/n!]. -/
abbrev AwayFactorial (n : ℕ) := Localization.Away (n.factorial : ℤ)

def awayToRat (n : ℕ) : AwayFactorial n →+* ℚ :=
  IsLocalization.Away.lift _ (RingTower.factorial_unit ℤ ℚ n)

variable [BasicFacts.{0}]

theorem sft_descends_rat (X : SchFT ℚ)
    (P : MorphismProperty Scheme.{0}) [Spreads P] (h : P X.π) :
    ∀ᶠ n in atTop, ∃ M : SchFT (AwayFactorial n),
      P M.π ∧ Nonempty (X ≅ M.baseChange (Sp.map (awayToRat n))) :=
  sft_descends (RingTower.factorial ℤ ℚ).spec X (sft_fp X) P h

theorem cell_descends_rat (X : Cell (SchFT ℚ))
    (P : MorphismProperty Scheme.{0}) [Spreads P] (h : ∀ j, P (X.X j).π) :
    ∀ᶠ n in atTop, ∃ M : Cell (SchFT (AwayFactorial n)),
      (∀ j, P (M.X j).π) ∧ Nonempty (X ≅ M.bch (Sp.map (awayToRat n))) :=
  cell_descends (RingTower.factorial ℤ ℚ).spec X (fun j => sft_fp (X.X j)) P h

omit [BasicFacts] in
lemma eventually_awayToPadicInt (n : ℕ) :
    ∀ᶠ p : Nat.Primes in cofinite, Nonempty (AwayFactorial n →+* ℤ_[p]) := by
  filter_upwards [primes_eventually_coprime n.factorial_ne_zero] with p hp
  refine ⟨IsLocalization.Away.lift (n.factorial : ℤ) (g := algebraMap ℤ ℤ_[p]) ?_⟩
  rw [map_natCast, PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
  exact hp

omit [BasicFacts] in
private lemma sq {p : Nat.Primes} {n : ℕ} (g : AwayFactorial n →+* ℤ_[p]) :
    Sp.map (algebraMap ℚ ℚ_[p]) ≫ Sp.map (awayToRat n) =
      Sp.map (algebraMap ℤ_[p] ℚ_[p]) ≫ Sp.map g := by
  rw [← Sp.map_comp, ← Sp.map_comp]
  exact congrArg Sp.map (IsLocalization.ringHom_ext
    (Submonoid.powers (n.factorial : ℤ)) (Subsingleton.elim _ _))

variable (P : MorphismProperty Scheme.{0}) [Spreads P] [P.IsStableUnderBaseChange]

theorem sft_models (X : SchFT ℚ) (h : P X.π) :
    ∀ᶠ p : Nat.Primes in cofinite, ∃ M : SchFT ℤ_[p],
      P M.π ∧ Nonempty (X.baseChange (Sp.map (algebraMap ℚ ℚ_[p])) ≅
        M.baseChange (Sp.map (algebraMap ℤ_[p] ℚ_[p]))) := by
  obtain ⟨n, Y, hY, ⟨e⟩⟩ := (sft_descends_rat X P h).exists
  filter_upwards [eventually_awayToPadicInt n] with p ⟨g⟩
  refine ⟨Y.baseChange (Sp.map g),
    MorphismProperty.of_isPullback (Y.cart _).pb hY, ⟨?_⟩⟩
  exact (SFT.baseChangeFunctor _).mapIso e ≪≫
    Y.baseChangeCompIso _ _ _ (sq g) ≪≫ (Y.baseChangeCompIso _ _ _ rfl).symm

theorem cell_models (X : Cell (SchFT ℚ)) (h : ∀ j, P (X.X j).π) :
    ∀ᶠ p : Nat.Primes in cofinite, ∃ M : Cell (SchFT ℤ_[p]),
      (∀ j, P (M.X j).π) ∧ Nonempty (X.bch (Sp.map (algebraMap ℚ ℚ_[p])) ≅
        M.bch (Sp.map (algebraMap ℤ_[p] ℚ_[p]))) := by
  obtain ⟨n, Y, hY, ⟨e⟩⟩ := (cell_descends_rat X P h).exists
  filter_upwards [eventually_awayToPadicInt n] with p ⟨g⟩
  refine ⟨Y.bch (Sp.map g), fun j =>
    MorphismProperty.of_isPullback ((Y.X j).cart _).pb (hY j), ⟨?_⟩⟩
  exact (Cell.mapFunctor (SFT.baseChangeFunctor _)).mapIso e ≪≫
    Y.bchCompIso _ _ _ (sq g) ≪≫ (Y.bchCompIso _ _ _ rfl).symm
end OAI.NumberTheory.Transcendence.Spread
