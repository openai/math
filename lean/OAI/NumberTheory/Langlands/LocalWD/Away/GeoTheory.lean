module

public import OAI.NumberTheory.Langlands.LocalWD.GeoCore
public import OAI.NumberTheory.Langlands.LocalWD.Away.Parameter
public import OAI.NumberTheory.Langlands.LocalWD.Away.Comparison
import OAI.NumberTheory.Langlands.AwayIndependence

/-!
# Realization away from the coefficient prime
-/

public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LocalWD.Away

open ArithmeticGeometry.Langlands

open Comparison Local LocalWeil WeilDegree

section
variable {k G W : Type} [Field k] [CharZero k] [Group G] [Group W] [TopologicalSpace W]
  [WeilDegree W] {c : W → k} (σ : k →+* k)

open Polynomial

private theorem action_map (h : ∀ w, σ (c w) = c w) (w : W) (P : k[X]) :
    (action c w P).map σ = action c w (P.map σ) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => simp [hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp [action, normChar_apply, h]

private def transport (hc : IsParameter c) (i : W →* G) (h : ∀ w, σ (c w) = c w) :
    (comparison hc i).Transport (comparison hc i) σ where
  ψ := Polynomial.mapRingHom σ
  alg _ := Polynomial.map_C σ
  j := id
  small := Filter.tendsto_id
  τ _ := rfl
  t := action_map (W := W) σ h
  π _ := rfl
  s := action_map σ h
  d _ := (derivative_map _ _).symm

end

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {p : ℕ} [Fact p.Prime]

local notation "R" => QpBar p
local notation "i" => ContinuousMonoidHom.toMonoidHom (toGalois K)
local notation "GalRep" => FRep R (AbsGal K)

variable (s : KummerSystem K p) (hc : IsParameter (parameter s))
  (hne : (resChar K).val ≠ p)
  (hx : ‖s.x‖ < 1)
  (hχ : ∀ w, incl (cyclo K p (toGalois K w)).val = normChar _ _ w)

local notation "A" => comparison hc i

include hχ in
private theorem tateLine (a : ℤ) :
    (A).HasFrame (FRep.tateLine K p a) (WD.tate 1 a) := by
  refine Realizes.frame (realizes_of_zero ?_ rfl) hc
  refine ⟨.mk (LinearEquiv.refl R R) fun w => LinearMap.ext fun x => ?_⟩
  change ((1 : FRep R (LocalWeil K)).tateWeil a).ρ w x =
    incl (cyclo K p (toGalois K w)).val ^ a • x
  rw [FRep.tateWeil_apply, hχ]
  rfl

include hne hx hχ

private theorem admissible {X : GalRep} (h : X.IsContinuous) : (A).Admissible X := by
  obtain ⟨D, hD⟩ := exists_deligne s hx hχ hne h
  exact ⟨D, hD.frame hc⟩

variable [LocalWDData]
  (ha : extract K p = (comparison hc (toGalois K).toMonoidHom).realization)
include ha

theorem core [PeriodRings] : Core (A) where
  actual := ha
  admits h := admissible s hc hne hx hχ h.isContinuous
  π := rfl
  small := by
    change Filter.Tendsto (toGalois K) (nhds 1) (nhds 1)
    have h : Continuous (toGalois K) := (toGalois K).continuous
    simpa using h.tendsto 1
  line := tateLine s hc hχ
  transport σ := ⟨transport _ _ _ (fun _ => σ.commutes _)⟩

theorem realizes {X : GalRep} (h : X.IsContinuous) :
    Realizes (parameter s) (X.comp i) X.localWD := by
  obtain ⟨D, hD⟩ := exists_deligne s hx hχ hne h
  obtain ⟨F⟩ := hD.frame hc
  apply hD.of_iso
  change ((extract K p).obj X).Iso D
  rw [ha]
  exact ((A).frame ⟨D, ⟨F⟩⟩).iso F

theorem deligne : Deligne K p :=
  fun h => ⟨_, hc, realizes s hc hne hx hχ ha h⟩

end OAI.NumberTheory.Langlands.LocalWD.Away
