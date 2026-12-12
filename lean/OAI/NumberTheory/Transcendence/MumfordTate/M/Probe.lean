module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.Flag
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Space

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open Matrix Curves

/-- Betti coordinates, without compatibility conditions. -/
structure Probe (B : L.Base) (U F T : Type)
    [Fintype U] [DecidableEq U] [Fintype F] [DecidableEq F]
    [Fintype T] [DecidableEq T] where
  mon : B.Loop → GL (U ⊕ F ⊕ T) ℤ
  η : U ⊕ F ⊕ T → ℤ
  b : GL F ℚ

/-- GL-valued comparison matrices on path classes. No axioms. -/
structure Periods (B : L.Base) (C : Type) [Fintype C] [DecidableEq C] where
  toFun : {x : B.plane} → πpath B.anchor x → GL C ℂ

variable {B : L.Base} {U F T : Type}
  [Fintype U] [DecidableEq U] [Fintype F] [DecidableEq F]
  [Fintype T] [DecidableEq T]

namespace Periods

variable {C : Type} [Fintype C] [DecidableEq C]

instance : CoeFun (Periods B C)
    (fun _ => {x : B.plane} → πpath B.anchor x → GL C ℂ) where coe := @Periods.toFun _ _ _ _

variable (A : Periods B C)

/-- Comparison for the basepoint. -/
abbrev base : GL C ℂ := A (.refl _)

/-- Continuation near an ordinary point. -/
abbrev near {x : B.plane} (γ : πpath B.anchor x) (z : ℂ) : GL C ℂ :=
  A (γ.trans (direct x (toU _ z)))

@[simp]
theorem near_self {x : B.plane} (γ : πpath B.anchor x) : A.near γ (x : ℂ) = A γ := by
  rw [near, toU_coe x, direct_refl, Path.Homotopic.Quotient.trans_refl]

/-- Analytic continuation. -/
def IsAnalytic : Prop :=
  ∀ {x : B.plane} (γ : πpath B.anchor x) (i j),
    AnalyticAt ℂ (fun z => (A.near γ z).val i j) (x : ℂ)

end Periods

namespace Probe

variable (P : Probe B U F T)

abbrev monQ (γ : B.Loop) : GL (U ⊕ F ⊕ T) ℚ :=
  GeneralLinearGroup.map (algebraMap ℤ ℚ) (P.mon γ)

abbrev monC (γ : B.Loop) : GL (U ⊕ F ⊕ T) ℂ :=
  GeneralLinearGroup.map (algebraMap ℤ ℂ) (P.mon γ)

abbrev ηQ : U ⊕ F ⊕ T → ℚ := fun i => P.η i

abbrev ηC : U ⊕ F ⊕ T → ℂ := fun i => P.η i

abbrev bC : GL F ℂ := GeneralLinearGroup.map (algebraMap ℚ ℂ) P.b

/-- Nondegeneracy and monodromy conditions. -/
structure Valid : Prop where
  good (γ : B.Loop) : IsGood (P.monQ γ).val P.b.val P.b.val 1 1
  ne : fpart P.η ≠ 0
  span : Submodule.span ℚ
    (Set.range (fun γ => readVec ((P.monQ γ).val *ᵥ P.ηQ))) = ⊤

theorem Valid.flag {P : Probe B U F T} (h : P.Valid) (γ : B.Loop) :
    IsFlag (P.mon γ).val :=
  .of_map (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ..)
    (h.good γ).flag

/-- The flat data when the writer uses factor s (Tate period). -/
def flat (h : P.Valid) (s : ℂ) : L.FlatData T F where
  toBase := B
  M γ := (h.flag γ).extGL
  R := readVec P.η
  W := s • (P.bC.val *ᵥ fpart P.ηC)

/-- Period compatibility independent of adaptation. -/
structure IsPeriod (A : Periods B (U ⊕ F ⊕ T)) : Prop where
  analytic : A.IsAnalytic
  mon (p : B.Loop) {x : B.plane} (γ : πpath B.anchor x) :
    A (p.trans γ) = A γ * P.monC p

open Polynomial in
/-- Adapted frame data. In it comparison preserves flag; the pairing on F
is polynomial, and comparison on T is constant. -/
structure Adapted (A : Periods B (U ⊕ F ⊕ T)) (s : ℂ) where
  dualP : GL T ℂ
  pairPoly : Matrix F F ℚ[X]
  good {x : B.plane} (γ : πpath B.anchor x) :
    IsGood (A γ).val P.bC.val
      (pairPoly.map (eval₂RingHom (algebraMap ℚ ℂ) (x : ℂ)))
      s dualP.val
  unit : IsUnit (pairPoly.map (algebraMap ℚ[X] B.line.R))

end Probe

namespace Periods

variable {C : Type} [Fintype C] [DecidableEq C]

/-- Series expression of a class at the cusp in periods A. -/
structure IsCusp (A : Periods B C) (v : C → ℂ) (η : C → PowerSeries ℚ) : Prop where
  denom (i) : L.PSDenom (η i)
  sums : ∃ δ : ℝ, 0 < δ ∧
    ∀ (x : B.plane), ‖(x : ℂ)‖ < δ →
    ∀ p : Path B.anchor x, B.InCusp p →
      ∀ i, HasSum (fun j => ((PowerSeries.coeff j (η i) : ℚ) : ℂ) * (x : ℂ)^j)
        (((A (.mk p)).val *ᵥ v) i)

end Periods

namespace Probe

variable (P : Probe B U F T) (A : Periods B (U ⊕ F ⊕ T))

abbrev IsCusp (η : U ⊕ F ⊕ T → PowerSeries ℚ) : Prop := A.IsCusp P.ηC η

/-- The data for extracting a core. -/
structure Complete (s : ℂ) (η : U ⊕ F ⊕ T → PowerSeries ℚ)
    extends P.Adapted A s where
  valid : P.Valid
  isPeriod : P.IsPeriod A
  s_ne : s ≠ 0
  isCusp : P.IsCusp A η

end Probe

end OAI.NumberTheory.Transcendence.MumfordTate.M
