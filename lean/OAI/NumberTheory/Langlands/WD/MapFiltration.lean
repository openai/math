module

public import OAI.NumberTheory.Langlands.WD.Filtration
public import OAI.NumberTheory.Langlands.WD.MapBasic
public import OAI.NumberTheory.Langlands.Submodule
import OAI.NumberTheory.Langlands.FRep.ScalarSubquot

/-!
# Monodromy filtration and scalar extension

Compatibility also for kernel, coinvariants and primitive quotients.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

variable {k l W : Type} [Field k] [Field l] [CharZero k] [CharZero l]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  (D : WD k W) (σ : k →+* l)

theorem pow_N_toMap (m : ℕ) (x : D) :
    ((D.map σ).N ^ m) (D.toMap σ x) = D.toMap σ ((D.N ^ m) x) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
      ih, N_toMap]

theorem spanMap_fil (j : ℤ) :
    spanMap (D.toMap σ) (D.fil j) = (D.map σ).fil j := by
  unfold fil
  have h := D.isBC_toMap σ
  simp_rw [spanMap_iSup, spanMap_image (D.pow_N_toMap σ _),
    h.spanMap_ker_field h (D.pow_N_toMap σ _)]

theorem map_gr (j : ℤ) : ((D.gr j).map σ).Iso ((D.map σ).gr j) :=
  FRep.map_subquot_of_isBC _ (D.isBC_toMap σ)
    (fun g x => (D.ρ_toMap σ g x).symm) (D.spanMap_fil σ _) (D.spanMap_fil σ _)

theorem map_ker : (D.ker.map σ).Iso (D.map σ).ker :=
  FRep.map_sub_of_isBC _ (D.isBC_toMap σ)
    (fun g x => (D.ρ_toMap σ g x).symm)
    ((D.isBC_toMap σ).spanMap_ker_field (D.isBC_toMap σ) (D.N_toMap σ))

theorem spanMap_rangeSub :
    spanMap (D.toMap σ) D.rangeSub.toSubmodule = (D.map σ).rangeSub.toSubmodule :=
  (D.isBC_toMap σ).spanMap_range (D.N_toMap σ)

/-- Canonical semilinear map on coinvariants. -/
def toMapCoinv : D.coinv →ₛₗ[σ] (D.map σ).coinv :=
  D.rangeSub.toSubmodule.mapQ _ _ (spanMap_le.mp (D.spanMap_rangeSub σ).le)

theorem isBC_toMapCoinv : IsBC (D.toMapCoinv σ) :=
  (D.isBC_toMap σ).mapQ_of_eq (D.spanMap_rangeSub σ)

@[simp] theorem toMapCoinv_projection (x : D) :
    D.toMapCoinv σ (D.coinvProjection x) = (D.map σ).coinvProjection (D.toMap σ x) := rfl

theorem toMapCoinv_ρ (g : W) (x : D.coinv) :
    D.toMapCoinv σ (D.coinv.ρ g x) = (D.map σ).coinv.ρ g (D.toMapCoinv σ x) := by
  obtain ⟨x, rfl⟩ := D.coinvProjection_surjective x
  exact congrArg (D.map σ).coinvProjection (D.ρ_toMap σ g x).symm

theorem map_coinv : (D.coinv.map σ).Iso (D.map σ).coinv :=
  FRep.iso_map_of_isBC _ (D.toMapCoinv_ρ σ) (D.isBC_toMapCoinv σ)

theorem spanMap_coinvFil (n : ℕ) :
    spanMap (D.toMapCoinv σ) (D.coinvFil n).toSubmodule =
      ((D.map σ).coinvFil n).toSubmodule := by
  have h := D.isBC_toMap σ
  exact (spanMap_image
    (u := D.coinvProjection.toLinearMap) (v := (D.map σ).coinvProjection.toLinearMap)
    (fun x => (D.toMapCoinv_projection σ x).symm) _).trans
      (congrArg (Submodule.map _) (h.spanMap_ker_field h (D.pow_N_toMap σ n)))

theorem map_top_iso (m : ℕ) : ((D.top m).map σ).Iso ((D.map σ).top m) :=
  FRep.map_subquot_of_isBC _ (D.isBC_toMapCoinv σ) (D.toMapCoinv_ρ σ)
    (D.spanMap_coinvFil σ _) (D.spanMap_coinvFil σ _)

end OAI.NumberTheory.Langlands.WD
